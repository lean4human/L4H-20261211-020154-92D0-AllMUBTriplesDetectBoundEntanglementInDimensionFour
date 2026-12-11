import Mathlib

def wishpool_target_prop : Prop :=
  let positiveSemidefinite := fun
      (A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) =>
    Matrix.conjTranspose A = A ∧
      ∀ v : Fin 4 × Fin 4 → ℂ,
        0 ≤ (Finset.sum Finset.univ (fun p =>
          Finset.sum Finset.univ (fun q => star (v p) * A p q * v q))).re
  let partialTranspose := fun
      (A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) =>
    (fun p q => A (p.1, q.2) (q.1, p.2) :
      Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
  let witness := fun (bases : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (s : Fin 4) =>
    let shifted := Finset.sum Finset.univ (fun i : Fin 4 =>
      Matrix.single (i, i + s) (i, i + s) (1 : ℂ))
    let unshifted := Finset.sum
      ((Finset.univ : Finset (Fin 3)).filter (fun a => a ≠ 0)) (fun a =>
        Finset.sum Finset.univ (fun i : Fin 4 =>
          let column := fun x : Fin 4 => bases a x i
          let projector := Matrix.vecMulVec column (star column)
          Matrix.kronecker projector (projector.map (star : ℂ → ℂ))))
    (3 / 2 : ℂ) • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) -
      shifted - unshifted
  ∀ bases : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ,
    (∀ a, bases a ∈ Matrix.unitaryGroup (Fin 4) ℂ) →
    bases 0 = 1 →
    (∀ a b : Fin 3, a ≠ b → ∀ i j : Fin 4,
      ‖(Matrix.conjTranspose (bases a) * bases b) i j‖ ^ 2 = (1 / 4 : ℝ)) →
    ∃ (s : Fin 4) (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ),
      positiveSemidefinite ρ ∧ Matrix.trace ρ = (1 : ℂ) ∧
      positiveSemidefinite (partialTranspose ρ) ∧
      (Matrix.trace (witness bases s * ρ)).re < 0
