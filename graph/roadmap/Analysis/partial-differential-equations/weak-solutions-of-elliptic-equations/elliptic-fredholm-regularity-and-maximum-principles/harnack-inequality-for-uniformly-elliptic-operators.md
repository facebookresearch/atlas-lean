# Harnack inequality for second-order uniformly elliptic equations

Nonnegative solutions of a uniformly elliptic second-order equation on a connected open domain have comparable supremum and infimum on every compactly contained connected subdomain, with a constant independent of the solution.

Let $U \subseteq \mathbb{R}^n$ be open, let $V \subset\subset U$ be a connected open subset, and let $L$ be uniformly elliptic with ellipticity constant $\theta > 0$ and bounded coefficients ($\|a^{ij}\|_{L^\infty}, \|b^i\|_{L^\infty}, \|c\|_{L^\infty} \le \Lambda$). Then there exists a constant $C = C(n, \theta, \Lambda, U, V) > 0$ such that:

1. (**Moser Harnack inequality, divergence form**) every nonnegative weak solution $u \in H^1(U)$ of $-\operatorname{div}(A \nabla u) = 0$ (or general divergence-form $Lu = 0$ with $L^\infty$ coefficients) satisfies

$$
\operatorname*{ess\,sup}_V u \le C \, \operatorname*{ess\,inf}_V u;
$$

2. (**Krylov–Safonov Harnack inequality, nondivergence form**) every nonnegative classical (or strong $W^{2,n}_{\mathrm{loc}}$) solution $u$ of $-\sum_{i,j} a^{ij} u_{x_i x_j} + \sum_i b^i u_{x_i} + c u = 0$ with bounded measurable $a^{ij}, b^i, c$ satisfies $\sup_V u \le C \inf_V u$.

This generalizes Harnack's inequality for harmonic functions from the Laplacian to variable-coefficient and measurable-coefficient elliptic operators.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)
- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)

## Proof depends on

- [Strong maximum principle for uniformly elliptic operators](strong-maximum-principle-for-elliptic-operators.md)
- [Caccioppoli energy inequality for divergence-form elliptic equations](caccioppoli-inequality-for-divergence-elliptic.md)

## Expansion

A complete decomposition splits the divergence and nondivergence theories into separate leaf chains: (1) Moser iteration for divergence-form weak subsolutions (local boundedness $\operatorname*{ess\,sup}_{B_{R/2}} u \le C R^{-n/2} \|u\|_{L^2(B_R)}$); (2) weak Harnack inequality for nonnegative divergence-form supersolutions via the John–Nirenberg BMO estimate for $\log(u + \varepsilon)$ and reverse Moser iteration; (3) combination into Moser's Harnack inequality; and (4) separately for nondivergence form, the Aleksandrov–Bakelman–Pucci maximum principle, the Krylov–Safonov weak Harnack inequality (GT Theorem 9.22), and the full nondivergence Harnack inequality (GT Corollary 9.25).

## Sources

- [J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591](https://doi.org/10.1002/cpa.3160140329).
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.8, Theorem 8.20, p. 199, and Section 9.8, Corollary 9.25, p. 250.
- [N. V. Krylov and M. V. Safonov, A certain property of solutions of parabolic equations with measurable coefficients, *Math. USSR Izv.* 16 (1981), 151–164](https://doi.org/10.1070/IM1981v016n01ABEH001283).
