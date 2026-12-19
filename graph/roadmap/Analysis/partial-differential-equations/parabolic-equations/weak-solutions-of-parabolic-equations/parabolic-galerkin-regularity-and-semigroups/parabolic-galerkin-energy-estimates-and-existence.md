# Galerkin energy estimates, existence and uniqueness for linear parabolic PDEs

Every uniformly parabolic divergence-form linear initial-boundary-value problem with bounded measurable coefficients, $L^2$ initial data, and $L^2$ forcing admits a unique weak solution constructed by Faedo–Galerkin approximations.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set and let $T > 0$. Under the uniform ellipticity and $L^\infty(U_T)$ coefficient hypotheses of the weak parabolic formulation, for every $f \in L^2(0, T; L^2(U))$ and $g \in L^2(U)$, there exists a unique weak solution $u \in L^2(0, T; H^1_0(U)) \cap C([0, T]; L^2(U))$ with $u' \in L^2(0, T; H^{-1}(U))$. Moreover, there is a constant $C = C(U, T, \theta, a^{ij}, b^i, c) > 0$ such that

$$
\max_{0 \le t \le T} \|u(t)\|_{L^2(U)} + \|u\|_{L^2(0, T; H^1_0(U))} + \|u'\|_{L^2(0, T; H^{-1}(U))} \le C \bigl(\|f\|_{L^2(0, T; L^2(U))} + \|g\|_{L^2(U)}\bigr).
$$

The proof projects onto the span of the first $m$ Dirichlet Laplacian eigenfunctions to obtain a finite-dimensional linear ODE system, establishes uniform $m$-independent energy estimates via Gronwall's inequality, extracts a weakly convergent subsequence in $L^2(0, T; H^1_0(U))$ with weak derivative limit in $L^2(0, T; H^{-1}(U))$, verifies the initial trace, and obtains uniqueness from the Lions–Magenes energy identity.

## Depends on

- [Weak formulation of a second-order linear parabolic initial-boundary-value problem](weak-formulation-of-linear-parabolic-ibvp.md)
- [Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces](bochner-sobolev-lions-magenes-continuity.md)

## Proof depends on

- [Weak formulation of a second-order linear parabolic initial-boundary-value problem](weak-formulation-of-linear-parabolic-ibvp.md)
- [Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces](bochner-sobolev-lions-magenes-continuity.md)
- [Gronwall inequality in integral form](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.1.2, Theorems 2, 3, and 4 (Energy estimates, existence and uniqueness of weak solutions), pp. 375–381.
