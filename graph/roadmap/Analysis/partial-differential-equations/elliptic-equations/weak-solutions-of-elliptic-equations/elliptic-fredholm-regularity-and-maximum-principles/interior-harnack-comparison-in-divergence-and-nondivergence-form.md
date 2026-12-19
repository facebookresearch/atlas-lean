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
- [Essential supremum of a function](../../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): use the essential bounds for weak solutions, with the infimum obtained by negation.

## Proof depends on

- [Harnack comparison on balls for a measurable principal matrix](harnack-on-balls-for-a-measurable-principal-matrix.md): the smooth, principal-part-only case of the nondivergence assertion on concentric balls.
- [Caccioppoli energy inequality for divergence-form elliptic equations](caccioppoli-inequality-for-divergence-elliptic.md): energy input for the divergence equation without lower-order terms, not for the nondivergence proof.

## Expansion

For the divergence assertion, separate the local upper estimate for weak subsolutions and the weak Harnack estimate for nonnegative supersolutions. Record the logarithmic estimate, John–Nirenberg step and iteration needed for matching exponents, including the treatment of bounded lower-order coefficients.

For the nondivergence assertion, extend beyond the smooth principal-part case by establishing the ball comparison for classical and strong $W^{2,n}_{\mathrm{loc}}$ solutions with bounded measurable lower-order coefficients. Separate the Aleksandrov–Bakelman–Pucci estimate and the weak Harnack step for that setting. For each assertion, pass from local estimates to $V$ by a finite chain of overlapping interior balls, keeping the constant independent of the solution.

## Related results

- [Strong maximum principle for uniformly elliptic operators](strong-maximum-principle-for-elliptic-operators.md): this qualitative result assumes continuous coefficients and does not give a quantitative comparison for measurable coefficients.

## Sources

- [J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591](https://doi.org/10.1002/cpa.3160140329) (not read; unverified).
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.8, Theorem 8.20, p. 199, and Section 9.8, Corollary 9.25, p. 250 (not read; unverified).
- [N. V. Krylov and M. V. Safonov, A certain property of solutions of parabolic equations with measurable coefficients, *Math. USSR Izv.* 16 (1981), 151–164](https://doi.org/10.1070/IM1981v016n01ABEH001283) (not read; unverified).
- Xavier Cabré, [*Nondivergent elliptic equations on manifolds with nonnegative curvature*](https://web.mat.upc.edu/xavier.cabre/docs/curzercopy.pdf), *Communications on Pure and Applied Mathematics* 50 (1997), 623–665, author’s copy, §2, (2.1)–(2.2), p. 4, Theorem 2.1, (2.3), and pp. 26–28 for the smooth nondivergence case on balls without lower-order terms only.
