# Canonical orbitals for a Hermitian form

Let $D$ be a complex linear space of admissible spin-orbitals, with the $L^2$ inner product $\langle u,w\rangle=\sum_s\int_{\mathbb R^3}\overline{u(r,s)}w(r,s)\,dr$ summed over both spins. Let $a:D\times D\to\mathbb C$ be conjugate-linear in its first argument, linear in its second and Hermitian: $a(w,u)=\overline{a(u,w)}$. No boundedness of $a$ in the $L^2$ norm is required.

Fix $N\ge1$ orthonormal occupied orbitals $\varphi_1,\ldots,\varphi_N$ in $D$. Set $M_{ji}=a(\varphi_j,\varphi_i)$. The following conditions are equivalent:

1. For every $i$, $\operatorname{Re}a(\chi,\varphi_i)=0$ for all $\chi\in D$ orthogonal to every occupied orbital.
2. For every $i$ and every $\chi\in D$, the weak equation with multipliers holds:

    $$
    a(\chi,\varphi_i)=\sum_{j=1}^N M_{ji}\langle\chi,\varphi_j\rangle.
    $$

3. There are a complex $N\times N$ unitary matrix $U$ ($U^{\ast}U=UU^{\ast}=I_N$) and real numbers $\varepsilon_1,\ldots,\varepsilon_N$ such that the rotated orbitals $\psi_i=\sum_j\varphi_j U_{ji}$ satisfy

    $$
    a(\chi,\psi_i)=\varepsilon_i\langle\chi,\psi_i\rangle\qquad(1\le i\le N,\ \chi\in D).
    $$

The multiplier matrix in condition 2 is unique and Hermitian. Under these conditions any unitary $U$ with $U^{\ast}MU=\operatorname{diag}(\varepsilon_1,\ldots,\varepsilon_N)$ works in condition 3, where $U^{\ast}$ denotes the conjugate transpose. Every unitary rotation preserves orthonormality and the spin-summed density:

$$
\sum_{i,s}|\psi_i(r,s)|^2=\sum_{i,s}|\varphi_i(r,s)|^2\quad\text{for almost every }r.
$$

## Depends on

- [Electronic energy form](../molecular-hamiltonian-and-born-oppenheimer/electronic-energy-form.md) for admissible spin-orbitals.
- [Complex inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md) for the occupied components of a test orbital.
- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md) for the Hermitian multiplier matrix.

## Expansion

Separate the reduction from orthogonal tests to unrestricted tests on $D$ from the change of occupied basis preserving the density.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional Theory*, in *Density Functional Theory* (Springer, 2023), [arXiv:1912.10424v4](https://arxiv.org/abs/1912.10424v4), §2.4, p. 10, display before (19), for the orbital and density conventions. The equivalence, multiplier identification and rotation invariance are derived here.
- [Mathlib, `Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L126-L138) for unitary diagonalization with real eigenvalues.
