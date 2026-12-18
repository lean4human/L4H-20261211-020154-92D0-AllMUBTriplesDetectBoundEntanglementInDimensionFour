import Mathlib
import Target

open Matrix
open scoped BigOperators

private abbrev Gauss := ℤ × ℤ

private def gadd (a b : Gauss) : Gauss := (a.1 + b.1, a.2 + b.2)
private def gmul (a b : Gauss) : Gauss := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def gconj (a : Gauss) : Gauss := (a.1, -a.2)
private def gnorm2 (a : Gauss) : ℤ := a.1 * a.1 + a.2 * a.2

private def toC (a : Gauss) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

private lemma toC_add (a b : Gauss) : toC (gadd a b) = toC a + toC b := by
  simp [toC, gadd]; ring

private lemma toC_mul (a b : Gauss) : toC (gmul a b) = toC a * toC b := by
  simp [toC, gmul]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma toC_conj (a : Gauss) : toC (gconj a) = star (toC a) := by
  simp [toC, gconj]

private lemma norm_sq_toC (a : Gauss) : ‖toC a‖ ^ 2 = (gnorm2 a : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [toC, gnorm2]

private def gsum (f : Fin 4 → Gauss) : Gauss :=
  gadd (gadd (f 0) (f 1)) (gadd (f 2) (f 3))

private lemma toC_gsum (f : Fin 4 → Gauss) : toC (gsum f) = ∑ k : Fin 4, toC (f k) := by
  rw [Fin.sum_univ_four]
  simp [gsum, toC_add, add_assoc]

private def m1G (i j : Fin 4) : Gauss :=
  match i.val, j.val with
  | 0, _ => (1, 0)
  | 1, 0 => (1, 0) | 1, 1 => (0, 1) | 1, 2 => (-1, 0) | 1, 3 => (0, -1)
  | 2, 0 => (1, 0) | 2, 1 => (-1, 0) | 2, 2 => (1, 0) | 2, 3 => (-1, 0)
  | 3, 0 => (1, 0) | 3, 1 => (0, -1) | 3, 2 => (-1, 0) | 3, 3 => (0, 1)
  | _, _ => (0, 0)

private def m2G (i j : Fin 4) : Gauss :=
  let g := m1G i j
  if i.val = 2 then (-g.1, -g.2) else g

private lemma m1_star_mul : ∀ i j : Fin 4,
    gsum (fun k => gmul (gconj (m1G k i)) (m1G k j)) = if i = j then (4, 0) else (0, 0) := by
  decide

private lemma m2_star_mul : ∀ i j : Fin 4,
    gsum (fun k => gmul (gconj (m2G k i)) (m2G k j)) = if i = j then (4, 0) else (0, 0) := by
  decide

private lemma m1_norm : ∀ i j : Fin 4, gnorm2 (m1G i j) = 1 := by
  decide

private lemma m2_norm : ∀ i j : Fin 4, gnorm2 (m2G i j) = 1 := by
  decide

private lemma m12_mub : ∀ i j : Fin 4,
    gnorm2 (gsum (fun k => gmul (gconj (m1G k i)) (m2G k j))) = 4 := by
  decide

private lemma m21_mub : ∀ i j : Fin 4,
    gnorm2 (gsum (fun k => gmul (gconj (m2G k i)) (m1G k j))) = 4 := by
  decide

private noncomputable def U1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun i j => (2 : ℂ)⁻¹ * toC (m1G i j))

private noncomputable def U2 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun i j => (2 : ℂ)⁻¹ * toC (m2G i j))

private noncomputable def ceBases : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => 1
  | 1 => U1
  | 2 => U2

private lemma half_star : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  simp

private lemma unitary_of_gauss (mG : Fin 4 → Fin 4 → Gauss)
    (hstar : ∀ i j : Fin 4,
      gsum (fun k => gmul (gconj (mG k i)) (mG k j)) = if i = j then (4, 0) else (0, 0)) :
    Matrix.of (fun i j => (2 : ℂ)⁻¹ * toC (mG i j)) ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
    star_mul', half_star]
  have hsum : (∑ k : Fin 4,
      (2 : ℂ)⁻¹ * star (toC (mG k i)) * ((2 : ℂ)⁻¹ * toC (mG k j))) =
      (4 : ℂ)⁻¹ * toC (gsum (fun k => gmul (gconj (mG k i)) (mG k j))) := by
    rw [toC_gsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [toC_mul, toC_conj]
    ring
  rw [hsum, hstar i j]
  split_ifs <;> norm_num [toC]

private lemma ceBases_unitary : ∀ a : Fin 3, ceBases a ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro a
  fin_cases a
  · exact OneMemClass.one_mem _
  · exact unitary_of_gauss m1G m1_star_mul
  · exact unitary_of_gauss m2G m2_star_mul

private lemma norm_sq_half_toC (a : Gauss) (ha : gnorm2 a = 1) :
    ‖(2 : ℂ)⁻¹ * toC a‖ ^ 2 = (1 / 4 : ℝ) := by
  rw [norm_mul, mul_pow, norm_sq_toC, ha]
  norm_num

private lemma norm_sq_quarter_toC (a : Gauss) (ha : gnorm2 a = 4) :
    ‖(4 : ℂ)⁻¹ * toC a‖ ^ 2 = (1 / 4 : ℝ) := by
  rw [norm_mul, mul_pow, norm_sq_toC, ha]
  norm_num

private lemma mub_gauss (mA mB : Fin 4 → Fin 4 → Gauss)
    (hmub : ∀ i j : Fin 4, gnorm2 (gsum (fun k => gmul (gconj (mA k i)) (mB k j))) = 4) :
    ∀ i j : Fin 4,
      ‖(Matrix.conjTranspose (Matrix.of (fun r c => (2 : ℂ)⁻¹ * toC (mA r c))) *
        Matrix.of (fun r c => (2 : ℂ)⁻¹ * toC (mB r c))) i j‖ ^ 2 = (1 / 4 : ℝ) := by
  intro i j
  have hentry :
      (Matrix.conjTranspose (Matrix.of (fun r c => (2 : ℂ)⁻¹ * toC (mA r c))) *
        Matrix.of (fun r c => (2 : ℂ)⁻¹ * toC (mB r c))) i j =
      (4 : ℂ)⁻¹ * toC (gsum (fun k => gmul (gconj (mA k i)) (mB k j))) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_mul', half_star]
    rw [toC_gsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [toC_mul, toC_conj]
    ring
  rw [hentry]
  exact norm_sq_quarter_toC _ (hmub i j)

private lemma ceBases_mub : ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin 4,
    ‖(Matrix.conjTranspose (ceBases a) * ceBases b) i j‖ ^ 2 = (1 / 4 : ℝ) := by
  intro a b hab i j
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp only [ceBases, Matrix.conjTranspose_one, one_mul, U1, Matrix.of_apply]
    exact norm_sq_half_toC _ (m1_norm i j)
  · simp only [ceBases, Matrix.conjTranspose_one, one_mul, U2, Matrix.of_apply]
    exact norm_sq_half_toC _ (m2_norm i j)
  · simp only [ceBases, mul_one, U1, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_mul', half_star, ← toC_conj]
    refine norm_sq_half_toC _ ?_
    simp [gnorm2, gconj]
    simpa [gnorm2] using m1_norm j i
  · exact absurd rfl hab
  · exact mub_gauss m1G m2G m12_mub i j
  · simp only [ceBases, mul_one, U2, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_mul', half_star, ← toC_conj]
    refine norm_sq_half_toC _ ?_
    simp [gnorm2, gconj]
    simpa [gnorm2] using m2_norm j i
  · exact mub_gauss m2G m1G m21_mub i j
  · exact absurd rfl hab

private def w16G (s : Fin 4) (p q : Fin 4 × Fin 4) : Gauss :=
  let d1 : ℤ := if p = q then 24 else 0
  let d2 : ℤ := if p = q ∧ p.2 = p.1 + s then -16 else 0
  let t1 : Gauss := gsum (fun i =>
    gmul (gmul (m1G p.1 i) (gconj (m1G q.1 i)))
         (gmul (gconj (m1G p.2 i)) (m1G q.2 i)))
  let t2 : Gauss := gsum (fun i =>
    gmul (gmul (m2G p.1 i) (gconj (m2G q.1 i)))
         (gmul (gconj (m2G p.2 i)) (m2G q.2 i)))
  (d1 + d2 - t1.1 - t2.1, -t1.2 - t2.2)

private def ket (a b : Fin 4) : Fin 4 × Fin 4 → ℤ :=
  fun p => if p = (a, b) then 1 else 0

private def vdiff (a b c d : Fin 4) : Fin 4 × Fin 4 → ℤ :=
  fun p => ket a b p - ket c d p

private def vquad (a1 b1 a2 b2 a3 b3 a4 b4 : Fin 4) : Fin 4 × Fin 4 → ℤ :=
  fun p => ket a1 b1 p - ket a2 b2 p + ket a3 b3 p - ket a4 b4 p

private def vswap (v : Fin 4 × Fin 4 → ℤ) : Fin 4 × Fin 4 → ℤ :=
  fun p => v (p.2, p.1)

private def termsP1 : List (ℕ × (Fin 4 × Fin 4 → ℤ)) :=
  [ (2, vquad 0 0 1 1 2 2 3 3),
    (2, vdiff 1 1 3 3),
    (2, vdiff 1 3 3 1),
    (4, vdiff 0 3 1 0),
    (4, vdiff 2 1 3 2) ]

private def termsQ1 : List (ℕ × (Fin 4 × Fin 4 → ℤ)) :=
  [ (2, vquad 0 0 2 2 1 3 3 1),
    (4, vdiff 0 2 2 0) ]

private def termsP (s : Fin 4) : List (ℕ × (Fin 4 × Fin 4 → ℤ)) :=
  match s with
  | 0 =>
    [ (2, vdiff 0 1 3 0), (2, vdiff 1 2 2 3), (2, vdiff 0 2 2 0),
      (2, vdiff 1 3 3 1), (2, vdiff 0 3 1 0), (2, vdiff 2 1 3 2) ]
  | 1 => termsP1
  | 2 =>
    [ (2, vdiff 0 0 2 2), (2, vdiff 1 1 3 3), (2, vdiff 0 1 3 0),
      (2, vdiff 1 2 2 3), (2, vdiff 0 3 1 0), (2, vdiff 2 1 3 2) ]
  | 3 => termsP1.map (fun t => (t.1, vswap t.2))

private def termsQ (s : Fin 4) : List (ℕ × (Fin 4 × Fin 4 → ℤ)) :=
  match s with
  | 0 =>
    [ (2, vdiff 0 1 1 0), (2, vdiff 0 2 2 0), (2, vdiff 0 3 3 0),
      (2, vdiff 1 2 2 1), (2, vdiff 1 3 3 1), (2, vdiff 2 3 3 2) ]
  | 1 => termsQ1
  | 2 =>
    [ (2, vdiff 0 0 2 2), (2, vdiff 1 1 3 3), (2, vdiff 0 1 1 0),
      (2, vdiff 0 3 3 0), (2, vdiff 1 2 2 1), (2, vdiff 2 3 3 2) ]
  | 3 => termsQ1.map (fun t => (t.1, vswap t.2))

private def matZ (L : List (ℕ × (Fin 4 × Fin 4 → ℤ))) (p q : Fin 4 × Fin 4) : ℤ :=
  (L.map (fun t => (t.1 : ℤ) * t.2 p * t.2 q)).sum

private lemma decomp_eq : ∀ s : Fin 4, ∀ p q : Fin 4 × Fin 4,
    w16G s p q = (4 * (matZ (termsP s) p q + matZ (termsQ s) (p.1, q.2) (q.1, p.2)), 0) := by
  decide

private def matC (L : List (ℕ × (Fin 4 × Fin 4 → ℤ))) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  Matrix.of (fun p q => (matZ L p q : ℂ))

private def ptMat (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  fun p q => M (p.1, q.2) (q.1, p.2)

private lemma kronecker_gauss_entry (mG : Fin 4 → Fin 4 → Gauss) (p q : Fin 4 × Fin 4) :
    (∑ i : Fin 4,
      let column := fun x : Fin 4 => (2 : ℂ)⁻¹ * toC (mG x i)
      let projector := Matrix.vecMulVec column (star column)
      Matrix.kronecker projector (projector.map (star : ℂ → ℂ))) p q =
    (16 : ℂ)⁻¹ * toC (gsum (fun i =>
      gmul (gmul (mG p.1 i) (gconj (mG q.1 i)))
           (gmul (gconj (mG p.2 i)) (mG q.2 i)))) := by
  rw [Matrix.sum_apply, toC_gsum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star, half_star, toC_mul, toC_conj]
  ring

private lemma witness_ce_eq (s : Fin 4) :
    let shifted := Finset.sum Finset.univ (fun i : Fin 4 =>
      Matrix.single (i, i + s) (i, i + s) (1 : ℂ))
    let unshifted := Finset.sum
      ((Finset.univ : Finset (Fin 3)).filter (fun a => a ≠ 0)) (fun a =>
        Finset.sum Finset.univ (fun i : Fin 4 =>
          let column := fun x : Fin 4 => ceBases a x i
          let projector := Matrix.vecMulVec column (star column)
          Matrix.kronecker projector (projector.map (star : ℂ → ℂ))))
    (4 : ℂ) • ((3 / 2 : ℂ) • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) -
      shifted - unshifted) =
    matC (termsP s) + ptMat (matC (termsQ s)) := by
  intro shifted unshifted
  have hfilt : ((Finset.univ : Finset (Fin 3)).filter (fun a => a ≠ 0)) = {1, 2} := by
    decide
  ext p q
  have hshift : shifted p q = if p = q ∧ p.2 = p.1 + s then (1 : ℂ) else 0 := by
    dsimp only [shifted]
    rw [Matrix.sum_apply]
    have hterm : ∀ i : Fin 4,
        Matrix.single (i, i + s) (i, i + s) (1 : ℂ) p q =
        if i = p.1 ∧ p = q ∧ p.2 = p.1 + s then (1 : ℂ) else 0 := by
      intro i
      simp only [Matrix.single_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨hp, hq⟩
        have h1 : i = p.1 := congrArg Prod.fst hp
        exact ⟨h1, hp.symm.trans hq, by rw [← h1]; exact (congrArg Prod.snd hp).symm⟩
      · rintro ⟨hi, hpq, hp2⟩
        have hp : (i, i + s) = p := Prod.ext hi (by rw [hi, hp2])
        exact ⟨hp, hp.trans hpq⟩
    simp_rw [hterm]
    by_cases hcond : p = q ∧ p.2 = p.1 + s
    · rcases hcond with ⟨hpq, hp2⟩
      subst hpq
      simp [hp2]
    · simp [hcond]
  have hunshift : unshifted p q =
      (16 : ℂ)⁻¹ * toC (gsum (fun i =>
        gmul (gmul (m1G p.1 i) (gconj (m1G q.1 i)))
             (gmul (gconj (m1G p.2 i)) (m1G q.2 i)))) +
      (16 : ℂ)⁻¹ * toC (gsum (fun i =>
        gmul (gmul (m2G p.1 i) (gconj (m2G q.1 i)))
             (gmul (gconj (m2G p.2 i)) (m2G q.2 i)))) := by
    dsimp only [unshifted]
    rw [hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Matrix.add_apply]
    simp only [ceBases, U1, U2, Matrix.of_apply]
    rw [kronecker_gauss_entry m1G p q, kronecker_gauss_entry m2G p q]
  have hw : ((3 / 2 : ℂ) • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) -
      shifted - unshifted) p q = (16 : ℂ)⁻¹ * toC (w16G s p q) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hshift, hunshift, w16G, toC]
    split_ifs <;> push_cast <;> ring
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, ptMat, matC, Matrix.of_apply]
  rw [hw, decomp_eq s p q]
  simp only [toC]
  push_cast
  ring

private lemma trace_ptMat_mul
    (M A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    Matrix.trace (ptMat M * A) = Matrix.trace (M * ptMat A) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptMat]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma trace_rank1_nonneg (c : ℕ) (v : Fin 4 × Fin 4 → ℤ)
    (A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (hA : ∀ w : Fin 4 × Fin 4 → ℂ,
      0 ≤ (∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, star (w p) * A p q * w q).re) :
    0 ≤ (Matrix.trace (Matrix.of (fun p q => ((c : ℤ) * v p * v q : ℂ)) * A)).re := by
  have htr : Matrix.trace (Matrix.of (fun p q => ((c : ℤ) * v p * v q : ℂ)) * A) =
      (c : ℂ) * ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
        star (v q : ℂ) * A q p * (v p : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hv : star (v q : ℂ) = (v q : ℂ) := by simp
    rw [hv]
    push_cast
    ring
  rw [htr]
  have hre : ((c : ℂ) * ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
      star (v q : ℂ) * A q p * (v p : ℂ)).re =
      (c : ℝ) * (∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
        star (v q : ℂ) * A q p * (v p : ℂ)).re := by
    simp
  rw [hre]
  exact mul_nonneg (Nat.cast_nonneg c) (hA (fun p => (v p : ℂ)))

private lemma trace_matC_nonneg (L : List (ℕ × (Fin 4 × Fin 4 → ℤ)))
    (A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (hA : ∀ w : Fin 4 × Fin 4 → ℂ,
      0 ≤ (∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, star (w p) * A p q * w q).re) :
    0 ≤ (Matrix.trace (matC L * A)).re := by
  induction L with
  | nil =>
    have hzero : matC [] = 0 := by
      ext p q
      simp [matC, matZ]
    rw [hzero, zero_mul, Matrix.trace_zero]
    simp
  | cons hd tl ih =>
    have hsplit : matC (hd :: tl) =
        Matrix.of (fun p q => ((hd.1 : ℤ) * hd.2 p * hd.2 q : ℂ)) + matC tl := by
      ext p q
      simp [matC, matZ]
    rw [hsplit, add_mul, Matrix.trace_add, Complex.add_re]
    exact add_nonneg (trace_rank1_nonneg hd.1 hd.2 A hA) ih

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  dsimp only [wishpool_target_prop] at h
  obtain ⟨s, ρ, hρ_psd, _, hρ_pt_psd, hneg⟩ := h ceBases ceBases_unitary rfl ceBases_mub
  have h4 := witness_ce_eq s
  have htr4 : (Matrix.trace (((4 : ℂ) • (
      (3 / 2 : ℂ) • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) -
        (Finset.sum Finset.univ (fun i : Fin 4 =>
          Matrix.single (i, i + s) (i, i + s) (1 : ℂ))) -
        (Finset.sum ((Finset.univ : Finset (Fin 3)).filter (fun a => a ≠ 0)) (fun a =>
          Finset.sum Finset.univ (fun i : Fin 4 =>
            let column := fun x : Fin 4 => ceBases a x i
            let projector := Matrix.vecMulVec column (star column)
            Matrix.kronecker projector (projector.map (star : ℂ → ℂ))))))) * ρ)).re ≥ 0 := by
    rw [h4, add_mul, Matrix.trace_add, Complex.add_re, trace_ptMat_mul]
    exact add_nonneg
      (trace_matC_nonneg (termsP s) ρ hρ_psd.2)
      (trace_matC_nonneg (termsQ s) (ptMat ρ) hρ_pt_psd.2)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at htr4
  have hre4 : ((4 : ℂ) * Matrix.trace ((
      (3 / 2 : ℂ) • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) -
        (Finset.sum Finset.univ (fun i : Fin 4 =>
          Matrix.single (i, i + s) (i, i + s) (1 : ℂ))) -
        (Finset.sum ((Finset.univ : Finset (Fin 3)).filter (fun a => a ≠ 0)) (fun a =>
          Finset.sum Finset.univ (fun i : Fin 4 =>
            let column := fun x : Fin 4 => ceBases a x i
            let projector := Matrix.vecMulVec column (star column)
            Matrix.kronecker projector (projector.map (star : ℂ → ℂ)))))) * ρ)).re =
      4 * (Matrix.trace ((
      (3 / 2 : ℂ) • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) -
        (Finset.sum Finset.univ (fun i : Fin 4 =>
          Matrix.single (i, i + s) (i, i + s) (1 : ℂ))) -
        (Finset.sum ((Finset.univ : Finset (Fin 3)).filter (fun a => a ≠ 0)) (fun a =>
          Finset.sum Finset.univ (fun i : Fin 4 =>
            let column := fun x : Fin 4 => ceBases a x i
            let projector := Matrix.vecMulVec column (star column)
            Matrix.kronecker projector (projector.map (star : ℂ → ℂ)))))) * ρ)).re := by
    simp
  rw [hre4] at htr4
  linarith
