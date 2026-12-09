# Sharp Tikhonov filter bound for 1D second integration under a source condition

For the 1D Dirichlet second-integration operator $T$ ($\sigma_k = k^{-2}$), the source condition $x^\dagger = (T^* T)^{1/2} w$ ($\|w\|_{L^2} \le E$) characterizes $H^2(0, \pi) \cap H_0^1(0, \pi)$ with $\|(x^\dagger)''\|_{L^2} \le E$, and its discrete Tikhonov filter bounds attain exact equality $\frac{1}{2\sqrt{\alpha}}$ and $\frac{\sqrt{\alpha}}{2}$ at $\alpha = m^{-4}$.

**Theorem (Worked capstone sharp filter bound).** Let $T : L^2(0, \pi) \to L^2(0, \pi)$ be the [1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md) with singular system $(\sigma_k, e_k, e_k)_{k \ge 1}$, $\sigma_k = k^{-2}$.

1. **Sobolev characterization of $\nu = 1/2$:** A function $x^\dagger \in L^2(0, \pi)$ satisfies $x^\dagger = (T^* T)^{1/2} w$ for some $w \in L^2(0, \pi)$ with $\|w\|_{L^2} \le E$ ($E > 0$) if and only if $x^\dagger \in H^2(0, \pi) \cap H_0^1(0, \pi)$ with $\|(x^\dagger)''\|_{L^2} \le E$ (since $T^* = T \ge 0$ implies $(T^* T)^{1/2} = T$ and $w = -(x^\dagger)''$).
2. **Sharp discrete filter suprema:** For every $\alpha > 0$, the discrete noise and bias filter factors along $\sigma_k = k^{-2}$ satisfy

$$
\sup_{k \ge 1} \frac{k^{-2}}{k^{-4} + \alpha} \le \frac{1}{2\sqrt{\alpha}}, \qquad \sup_{k \ge 1} \frac{\alpha k^{-2}}{k^{-4} + \alpha} \le \frac{\sqrt{\alpha}}{2},
$$

with exact equality in both whenever $\alpha = m^{-4}$ for an integer $m \ge 1$ (attained uniquely at mode $k = m$).
3. **Mode-by-mode Tikhonov error bound:** Consequently, for any $\delta > 0$, any noisy datum $y^\delta \in L^2(0, \pi)$ with $\|y^\delta - T x^\dagger\|_{L^2} \le \delta$, and any $\alpha > 0$, the unique Tikhonov minimizer $x_\alpha^\delta = (T^* T + \alpha I)^{-1} T^* y^\delta$ satisfies the [small-noise Tikhonov bound](../../../not-yet-classified/tikhonov-consistency/consistency-bound.md)

$$
\|x_\alpha^\delta - x^\dagger\|_{L^2} \le \frac{\delta}{2\sqrt{\alpha}} + \frac{\sqrt{\alpha}\, E}{2}.
$$

**Proof.** Part (1) follows from $T e_k = k^{-2} e_k > 0$, which identifies $(T^* T)^{1/2} = T$ and $\operatorname{range}(T) = H^2(0, \pi) \cap H_0^1(0, \pi)$ with $-u'' = w$. For (2), AM–GM gives $\frac{\sigma}{\sigma^2 + \alpha} \le \frac{1}{2\sqrt{\alpha}}$ for all $\sigma > 0$, with equality iff $\sigma = \sqrt{\alpha}$; when $\alpha = m^{-4}$ ($m \in \mathbb{N}_{\ge 1}$), $\sigma_m = m^{-2} = \sqrt{\alpha}$ attains equality in both suprema. Expanding $x_\alpha^\delta - x^\dagger$ in $(e_k)_{k \ge 1}$ (or applying the general small-noise bound directly with $x^\dagger = T^* w$) gives (3).

## Depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Existence and uniqueness of the Tikhonov minimizer](../../../convex-analysis-and-variations/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)
- [Small-noise bound for Tikhonov regularization](../../../not-yet-classified/tikhonov-consistency/consistency-bound.md)

## Proof depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Small-noise bound for Tikhonov regularization](../../../not-yet-classified/tikhonov-consistency/consistency-bound.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 5.1.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
