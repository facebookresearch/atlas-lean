# Convergence and rates of Morozov's discrepancy principle for Tikhonov regularization

Tikhonov regularization with Morozov's discrepancy principle ($\tau > 1$) is a convergent regularization method on $\operatorname{range}(T)$, attains the optimal rate $O(\delta^{2\nu/(2\nu+1)})$ for $0 < \nu \le 1/2$, and saturates at $O(\sqrt{\delta})$ for compact operators with infinite-dimensional range.

**Theorem.** Let $T : H_1 \to H_2$ be a bounded linear operator between complex Hilbert spaces, let $x^\dagger \in (\ker T)^\perp$ with $y^\dagger = T x^\dagger \ne 0$, fix $\tau > 1$, and for $0 < \delta < \|y^\dagger\| / (\tau + 1)$ and $\|y^\delta - y^\dagger\| \le \delta$ let $\alpha(\delta, y^\delta) > 0$ be the unique [Morozov discrepancy parameter](morozov-discrepancy-principle-tikhonov.md).

1. **Convergence:** $\lim_{\delta \to 0^+} \sup_{\|y^\delta - y^\dagger\| \le \delta} \|x_{\alpha(\delta, y^\delta)}^\delta - x^\dagger\| = 0$.
2. **Optimal rate up to $\nu = 1/2$:** If $x^\dagger \in \mathcal{X}_{\nu, E}$ with $0 < \nu \le 1/2$ and $E > 0$, then

$$
\|x_{\alpha(\delta, y^\delta)}^\delta - x^\dagger\| \le C(\tau, \nu)\, E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)},
$$

where in particular at $\nu = 1/2$ (i.e. $x^\dagger = T^* w$ with $\|w\| \le E$) the bound is $O(\sqrt{\delta E})$.
3. **Saturation at $\nu = 1/2$:** Suppose in addition that $T$ is compact with infinite-dimensional range. If $\sup_{\|y^\delta - T x^\dagger\| \le \delta} \|x_{\alpha(\delta, y^\delta)}^\delta - x^\dagger\| = o(\sqrt{\delta})$ as $\delta \to 0^+$, then $x^\dagger = 0$ (contrast the a priori saturation $\nu_0 = 1$).

**Proof sketch.** By minimality of $x_\alpha^\delta$ for the Tikhonov functional, $\tau^2 \delta^2 + \alpha \|x_\alpha^\delta\|^2 = \|T x_\alpha^\delta - y^\delta\|^2 + \alpha \|x_\alpha^\delta\|^2 \le \|T x^\dagger - y^\delta\|^2 + \alpha \|x^\dagger\|^2 \le \delta^2 + \alpha \|x^\dagger\|^2$. Since $\tau > 1$, this yields $\|x_\alpha^\delta\| \le \|x^\dagger\|$ and $\|T(x_\alpha^\delta - x^\dagger)\| \le (\tau + 1)\delta$. Weak compactness and weak lower semicontinuity of the norm then force $x_\alpha^\delta \to x^\dagger$ strongly. Under $x^\dagger = (T^* T)^\nu w$ ($0 < \nu \le 1/2$), the bound $\|x_\alpha^\delta - x^\dagger\|^2 \le 2 \operatorname{Re} \langle x^\dagger, x^\dagger - x_\alpha^\delta \rangle$ combined with the interpolation inequality yields (2). The saturation statement (3) for compact operators with infinite-dimensional range is proved in Engl–Hanke–Neubauer (Section 4.3) by testing perturbations along orthogonal singular vectors so that the discrepancy equation pins $\alpha(\delta, y^\delta)$ strictly too large to beat $O(\sqrt{\delta})$ unless $x^\dagger = 0$.

## Depends on

- [Morozov's discrepancy principle for Tikhonov regularization](morozov-discrepancy-principle-tikhonov.md)
- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Qualification and saturation of Tikhonov regularization](tikhonov-qualification-and-saturation.md)

## Proof depends on

- [Morozov's discrepancy principle for Tikhonov regularization](morozov-discrepancy-principle-tikhonov.md)
- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Minimax worst-case error lower bound on Hölder source sets](holder-source-worst-case-error-lower-bound.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 4.3.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
