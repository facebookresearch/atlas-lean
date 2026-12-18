# Schuch-Verstraete Hardness of the Universal Functional

Ground energies of Hubbard models with local potentials and magnetic fields are QMA-complete to approximate, so computing the universal functional to inverse-polynomial accuracy is QMA-hard: an efficient exact functional would make QMA problems efficiently solvable.

Consider $N$ spin-$\frac12$ fermions on the vertices $V$ of a graph $G$ with $|V|=n$ and $N\le2n$, with annihilation operators $a_{i\sigma}$, occupations $n_i=\sum_\sigma a_{i\sigma}^\dagger a_{i\sigma}$ and spins $S_i=\frac12\sum_{\sigma\sigma'}a_{i\sigma}^\dagger\boldsymbol{\tau}_{\sigma\sigma'}a_{i\sigma'}$, where $\boldsymbol{\tau}$ is the vector of Pauli matrices. Let $t,U>0$ be rationals given as part of the input with polynomially many bits, and let

$$
H_0=-t\sum_{\{i,j\}\in E(G)}\sum_\sigma\bigl(a_{i\sigma}^\dagger a_{j\sigma}+a_{j\sigma}^\dagger a_{i\sigma}\bigr)+U\sum_{i}n_{i\uparrow}n_{i\downarrow},\qquad H(v,B)=H_0+\sum_iv_in_i+\sum_iB_i\cdot S_i ,
$$

with $v\in\mathbb{R}^n$ and $B\in(\mathbb{R}^3)^n$ given with polynomially many bits and polynomially bounded. Define the universal (spin-density) functional on the set $\mathcal{D}$ of local expectation vectors $(\nu,\mu)$ attained by $N$-fermion states,

$$
F[\nu,\mu]=\min\bigl\{\operatorname{Tr}(H_0\sigma):\ \sigma\ \text{an }N\text{-fermion density operator},\ \operatorname{Tr}(\sigma n_i)=\nu_i,\ \operatorname{Tr}(\sigma S_i)=\mu_i\ \forall i\bigr\},
$$

so that the ground energy is $E_0(v,B)=\min_{(\nu,\mu)\in\mathcal{D}}\bigl(F[\nu,\mu]+v\cdot\nu+B\cdot\mu\bigr)$.

(i) Given $G$, $N$, $t$, $U$, $v$, $B$ and thresholds $a<b$ with $b-a\ge1/\mathrm{poly}(n)$, deciding under the promise $E_0(v,B)\le a$ or $E_0(v,B)\ge b$ which case holds is QMA-complete. The hardness holds for instances with $U/t$ polynomially large in $n$.

(ii) Consequently, approximating $F$ (for the input $t,U$) to additive accuracy $1/\mathrm{poly}(n)$ is QMA-hard: every QMA promise problem is decided by a classical polynomial-time algorithm with access to an oracle returning such approximations of $F$.

## Context

Density functional theory replaces the many-electron problem by minimizing $F$ plus a linear term; this theorem shows the difficulty cannot disappear but is concentrated in the functional. It gives a complexity-theoretic reason why exact exchange-correlation functionals cannot be found efficiently in general.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i): membership in QMA follows from phase-estimation verification of a fermionic local Hamiltonian after a Jordan-Wigner-type encoding. Hardness reduces from the QMA-complete Heisenberg-type antiferromagnet with local fields: at half filling and $U/t$ polynomially large in $n$, second-order degenerate perturbation theory maps $H(v,B)$ onto $J\sum S_i\cdot S_j+\sum B_i\cdot S_i$ with controlled error, and the local fields encode the QMA instance. Part (ii): $F$ is convex on the convex set $\mathcal{D}$, so the minimization defining $E_0$ is a convex program in $4n$ variables whose value can be approximated with polynomially many oracle calls by ellipsoid-type methods. Prerequisites are QMA-completeness of the relevant spin model, a rigorous effective-Hamiltonian bound for the large-$U$ Hubbard model, convexity and Lipschitz control of $F$, and the oracle complexity of approximate convex minimization.

## Sources

- N. Schuch and F. Verstraete, Computational complexity of interacting electrons and fundamental limitations of density functional theory, Nature Phys. 5 (2009) 732-735. [doi:10.1038/nphys1370](https://doi.org/10.1038/nphys1370)
