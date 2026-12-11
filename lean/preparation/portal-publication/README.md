# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can every triple of mutually unbiased bases in dimension four detect bound entanglement?

## Original statement

    For every triple $\mathcal M_3=(B_0,B_1,B_2)$ of pairwise mutually unbiased orthonormal bases of $\mathbb C^4$, with $B_0$ the computational basis as in the paper, does there exist a shift $s\in\mathbb Z/4\mathbb Z$ and a density matrix $\rho$ on $\mathbb C^4\otimes\mathbb C^4$ such that
    $$
    \rho^\Gamma\succeq 0
    \qquad\text{and}\qquad
    \operatorname{tr}\bigl(W^\Gamma(\mathcal M_3,s)\rho\bigr)<0?
    $$
    Here $\Gamma$ is partial transposition on the second subsystem. The paper's separable-state bound implies that a state detected in this way is entangled.

## Source or original work

    Joonwoo Bae, Anindita Bera, Dariusz Chruściński, Beatrix C. Hiesmayr and Daniel McNulty. How many mutually unbiased bases are needed to detect bound entangled states? Journal of Physics A: Mathematical and Theoretical 55 (2022), 505303. DOI 10.1088/1751-8121/acaa16. Section VIII, opening paragraph on page 7 of the second arXiv version.

## Definitions and assumptions

    Let $B_0=(e_0,e_1,e_2,e_3)$ be the standard basis and write $B_a=(u_{a,0},u_{a,1},u_{a,2},u_{a,3})$ for each basis, with $u_{0,i}=e_i$. Each basis is orthonormal, and $|\langle u_{a,i},u_{b,j}\rangle|^2=1/4$ for all distinct $a,b\in\{0,1,2\}$ and all $i,j\in\{0,1,2,3\}$.
    
    Set $E_\ell=e_\ell e_\ell^\dagger$ and $P_{a,i}=u_{a,i}u_{a,i}^\dagger$. The witness is the partial transpose of the operator in Equation (4).
    $$
    W^\Gamma(\mathcal M_3,s)=
    \frac32 I_{16}
    -\sum_{\ell=0}^3 E_\ell\otimes E_{\ell+s}
    -\sum_{a=1}^2\sum_{i=0}^3 P_{a,i}\otimes\overline{P_{a,i}}.
    $$
    The index $\ell+s$ is taken modulo four, and the bar denotes entrywise complex conjugation in the computational basis. A density matrix satisfies $\rho=\rho^\dagger\succeq 0$ and $\operatorname{tr}\rho=1$. Its partial transpose is given by $(\rho^\Gamma)_{(i,j),(k,\ell)}=\rho_{(i,\ell),(k,j)}$. The witness and state are Hermitian, so their product has real trace.
