# Coleman's ensemble $N$-representability theorem for 1-RDMs

A Hermitian matrix on a finite-dimensional one-particle space is the one-particle reduced density matrix of some mixed state of $N$ fermions if and only if its eigenvalues lie in $[0,1]$ and its trace is $N$.

Setting. Let $1\le N\le d$, let $\mathfrak h=\mathbb C^d$ be the one-particle space (for example spanned by $d$ spin-orbitals) and $\bigwedge^N\mathfrak h$ the $N$-fermion space with fermionic creation and annihilation operators $a^*(f)$, $a(f)$. An $N$-fermion density matrix is an operator $\Gamma\ge0$ on $\bigwedge^N\mathfrak h$ with $\operatorname{tr}\Gamma=1$. Its one-particle reduced density matrix (1-RDM) is the operator $\gamma_\Gamma$ on $\mathfrak h$ defined by

$$\langle g,\gamma_\Gamma f\rangle=\operatorname{tr}\big(\Gamma\,a^*(f)a(g)\big)\qquad(f,g\in\mathfrak h),$$

equivalently $\gamma_\Gamma=N\operatorname{tr}_{2,\dots,N}\Gamma$, where $\Gamma$ is viewed as an operator on $\mathfrak h\otimes\mathfrak h^{\otimes(N-1)}\supset\bigwedge^N\mathfrak h$ and $\operatorname{tr}_{2,\dots,N}$ is the partial trace over the second factor $\mathfrak h^{\otimes(N-1)}$; thus $\operatorname{tr}\gamma_\Gamma=N$.

Theorem. For a Hermitian operator $\gamma$ on $\mathfrak h$ the following are equivalent:

1. $\gamma=\gamma_\Gamma$ for some $N$-fermion density matrix $\Gamma$;
2. $0\le\gamma\le1$ and $\operatorname{tr}\gamma=N$.

Moreover, in that case $\Gamma$ can be chosen as a convex combination of at most $d$ projections onto Slater determinants built from the eigenvectors of $\gamma$.

## Context

Graduate. The theorem identifies the convex set over which ensemble reduced density matrix functional theory and extended Hartree–Fock theory optimize, and the bound $\gamma\le1$ is the mathematical form of the Pauli principle for mixed states. For pure states additional generalized Pauli constraints appear ([Klyachko's theorem](klyachko-pure-state-n-representability-theorem.md)). Altunbulak and Klyachko recover the theorem as the case of a one-column Young diagram of their Theorem 3, whose majorization inequality $\lambda\preccurlyeq\nu$ then reads $0\le\lambda_i\le1$, and they note that its second part extends Coleman's result.

## Depends on

- [Slater determinant](slater-determinant.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Proof depends on

- [Canonical anticommutation relations](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/canonical-anticommutation-relations.md)
- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)
- [Slater determinant](slater-determinant.md)

## Expansion

(1) implies (2): $\langle f,\gamma_\Gamma f\rangle=\operatorname{tr}(\Gamma a^*(f)a(f))\ge0$, and by the canonical anticommutation relation $a^*(f)a(f)+a(f)a^*(f)=\|f\|^2$ we get $\langle f,\gamma_\Gamma f\rangle=\|f\|^2-\operatorname{tr}(\Gamma a(f)a^*(f))\le\|f\|^2$; the trace is $N$ because $\sum_ia^*(e_i)a(e_i)$ is the number operator, equal to $N$ on $\bigwedge^N\mathfrak h$. (2) implies (1): diagonalize $\gamma=\sum_i\lambda_i|e_i\rangle\langle e_i|$; the eigenvalue vector lies in the hypersimplex $\{\lambda\in[0,1]^d:\sum\lambda_i=N\}$, whose vertices are the $0/1$ vectors with exactly $N$ ones, so by Carathéodory's theorem $\lambda=\sum_\alpha t_\alpha\chi_{S_\alpha}$ with $t_\alpha\ge0$, $\sum t_\alpha=1$, $|S_\alpha|=N$, and at most $d$ terms. Let $\Phi_\alpha$ be the Slater determinant of $\{e_i:i\in S_\alpha\}$, whose 1-RDM is the projection onto their span, and set $\Gamma=\sum_\alpha t_\alpha|\Phi_\alpha\rangle\langle\Phi_\alpha|$; linearity of $\Gamma\mapsto\gamma_\Gamma$ gives $\gamma_\Gamma=\gamma$. Missing prerequisites: the vertex description of the hypersimplex $\{\lambda\in[0,1]^d:\sum_i\lambda_i=N\}$ and Carathéodory's theorem for it, and the identification of the 1-RDM of a Slater determinant with the projection onto the span of its orbitals.

## Sources

- A. J. Coleman, *Structure of Fermion Density Matrices*, Reviews of Modern Physics 35 (1963), no. 3, 668–686. <https://doi.org/10.1103/revmodphys.35.668>
- Murat Altunbulak and Alexander Klyachko, *The Pauli Principle Revisited*, Communications in Mathematical Physics 282 (2008), no. 2, 287–322, §3, Theorem 3 and the remarks after its proof; numbers from arXiv:0802.0918v1. <https://doi.org/10.1007/s00220-008-0552-z>
