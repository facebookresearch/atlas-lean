# Lieb's convex-analytic Legendre–Fenchel duality theorem for DFT

The ground state energy is a concave function of the external potential, its Legendre–Fenchel transform is a convex universal density functional, and the energy is recovered by minimizing that functional plus the potential energy over $N$-representable densities.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$; the coefficient is immaterial), $q\ge1$ spin states and $N\ge1$. On $\mathcal H_N=L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^N)$ let $H_0=\sum_i-\frac12\Delta_i+\sum_{i < j}|x_i-x_j|^{-1}$ and, for $v\in L^{3/2}(\mathbb R^3)+L^\infty(\mathbb R^3)$ real, $E(v)=\inf\operatorname{spec}\big(H_0+\sum_iv(x_i)\big)$ (form sense). Let $X=L^1\cap L^3(\mathbb R^3)$, dual to $X^*=L^{3/2}+L^\infty$, and $\mathcal I_N=\{\rho\ge0:\sqrt\rho\in H^1(\mathbb R^3),\ \int\rho=N\}\subset X$. Define

$$F_{\mathrm L}(\rho)=\sup_{v\in X^*}\Big(E(v)-\int v\rho\Big)\qquad(\rho\in X).$$

Theorem.

1. $E$ is concave, finite and continuous on $X^*$.
2. $F_{\mathrm L}$ is convex and weakly lower semicontinuous on $X$, finite exactly on $\mathcal I_N$, and for every $v\in X^*$

    $$E(v)=\inf_{\rho\in\mathcal I_N}\Big(F_{\mathrm L}(\rho)+\int v\rho\Big).$$

3. For $\rho\in\mathcal I_N$, $F_{\mathrm L}(\rho)=\min\{\operatorname{Tr}(H_0\Gamma)\}$, the minimum over $N$-particle density matrices $\Gamma$ on $\mathcal H_N$ with density $\rho_\Gamma=\rho$; the minimum is attained. In particular $F_{\mathrm L}$ is the largest convex lower semicontinuous functional below the pure-state Levy–Lieb functional.

## Context

Research. Lieb's analysis puts the Hohenberg–Kohn and Levy constrained-search formulations of density-functional theory on a rigorous convex-analytic footing: $E$ and $F_{\mathrm L}$ are mutual Legendre–Fenchel transforms, and $\rho$ is the density of a ground state of $H_0+\sum_iv(x_i)$ (ensemble $v$-representable) exactly when $-v\in\partial F_{\mathrm L}(\rho)$. Lewin, Lieb and Seiringer review the mixed-state functional, the attainment of its infimum and the duality as Theorems 2 and 3 of their chapter.

## Depends on

- [Constrained-search variational principle](constrained-search-variational-principle.md)
- [N-representability of electron densities](n-representability-of-densities.md)

## Proof depends on

- [Constrained-search variational principle](constrained-search-variational-principle.md)
- [N-representability of electron densities](n-representability-of-densities.md)
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)

## Expansion

$E$ is an infimum of the affine functions $v\mapsto\langle\Psi,H_0\Psi\rangle+\int v\rho_\Psi$, hence concave; it is locally bounded: split a fixed $v\in X^*$ into a bounded part and a part with small $L^{3/2}$ norm; by Sobolev's inequality, for all potentials in a small ball about $v$ the potential energy is at most half of the kinetic energy plus a constant, which bounds $E$ from below there, and a fixed trial function bounds it from above. A concave function bounded near a point is continuous. ($E$ is not bounded on all bounded sets: for $N=1$ and a smooth compactly supported $w$ with $E(w) < 0$, the potentials $t^2w(tx)$ have the same $L^{3/2}$ norm for all $t > 0$ and energies $t^2E(w)$.) $F_{\mathrm L}$ is a supremum of continuous affine functions of $\rho$, so convex and lower semicontinuous. By the Fenchel–Moreau theorem for the dual pair $(X,X^*)$, $-E(-\cdot)$ is the biconjugate of its conjugate, which gives part 2. For part 3, define the mixed constrained-search functional $F_{\mathrm{DM}}$; it is convex, and lower semicontinuous by weak-$*$ compactness of density matrices with bounded kinetic energy whose densities converge in $X$ (no mass can escape, because densities that converge in $L^1$ are tight), so for each fixed density the minimum is attained. Since $E(v)=\inf_\rho(F_{\mathrm{DM}}(\rho)+\int v\rho)$, $F_{\mathrm{DM}}$ and $F_{\mathrm L}$ have the same conjugate, and both being convex and lower semicontinuous they coincide. The $N$-representability of every $\rho\in\mathcal I_N$ (a Slater determinant with density $\rho$) gives finiteness on $\mathcal I_N$. Missing prerequisites: the Sobolev inequality in $\mathbb R^3$, and compactness of density matrices with prescribed density.

## Sources

- Elliott H. Lieb, *Density functionals for coulomb systems*, International Journal of Quantum Chemistry 24 (1983), no. 3, 243–277. <https://doi.org/10.1002/qua.560240302>
- Mel Levy, *Universal variational functionals of electron densities, first-order density matrices, and natural spin-orbitals and solution of the v-representability problem*, Proceedings of the National Academy of Sciences 76 (1979), no. 12, 6062–6065. <https://doi.org/10.1073/pnas.76.12.6062>
- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Universal Functionals in Density Functional Theory*, in *Density Functional Theory*, Springer, 2023, 115–182, §2.1, Theorem 1 (representability of densities with $\sqrt\rho\in H^1$), and §2.2, Eqs. (9)–(11), Theorem 2 (existence of optimal mixed states) and Theorem 3 (duality); numbers from arXiv:1912.10424v4. <https://doi.org/10.1007/978-3-031-22340-2_3>
