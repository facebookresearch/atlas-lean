# Tikhonov error bound for 1D second integration under a source condition

For the 1D Dirichlet second-integration operator $T$ ($\sigma_k = k^{-2}$) and an exact solution $x^\dagger = (T^* T)^{1/2} w$ with $\|w\|_{L^2} \le E$, the Tikhonov minimizer for data at noise level $\delta$ has error at most $\frac{\delta}{2\sqrt{\alpha}} + \frac{\sqrt{\alpha}\, E}{2}$.

**Theorem.** Let $T : L^2(0, \pi) \to L^2(0, \pi)$ be the [1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md) with singular system $(\sigma_k, e_k, e_k)_{k \ge 1}$, $\sigma_k = k^{-2}$, let $E > 0$, and let $x^\dagger = (T^* T)^{1/2} w$ for some $w \in L^2(0, \pi)$ with $\|w\|_{L^2} \le E$. For any $\delta > 0$, any noisy datum $y^\delta \in L^2(0, \pi)$ with $\|y^\delta - T x^\dagger\|_{L^2} \le \delta$, and any $\alpha > 0$, the unique Tikhonov minimizer $x_\alpha^\delta = (T^* T + \alpha I)^{-1} T^* y^\delta$ satisfies the [small-noise Tikhonov bound](../../../not-yet-classified/tikhonov-consistency/consistency-bound.md)

$$
\|x_\alpha^\delta - x^\dagger\|_{L^2} \le \frac{\delta}{2\sqrt{\alpha}} + \frac{\sqrt{\alpha}\, E}{2}.
$$

## Depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Existence and uniqueness of the Tikhonov minimizer](../../../convex-analysis-and-variations/approximation-and-fitting/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)
- [Small-noise bound for Tikhonov regularization](../../../not-yet-classified/tikhonov-consistency/consistency-bound.md)

## Proof depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Small-noise bound for Tikhonov regularization](../../../not-yet-classified/tikhonov-consistency/consistency-bound.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 5.1.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
