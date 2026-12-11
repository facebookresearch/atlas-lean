# Semi-convergence and optimal stopping rates for Landweber iteration

For an operator with non-closed range, Landweber iterates on noisy data $y^\delta \notin \mathcal{D}(T^\dagger)$ diverge in norm as $k \to \infty$, whereas stopping at $k(\delta) \asymp (E/\delta)^{2/(2\nu+1)}$ restores convergence and attains the optimal rate $O(\delta^{2\nu/(2\nu+1)})$ for every $\nu > 0$.

**Theorem.** Let $T : H_1 \to H_2$ be a nonzero bounded linear operator between complex Hilbert spaces with non-closed range, let $0 < \omega \le 1/\|T\|^2$, and let $(x_k^\delta)_{k \ge 0}$ be the Landweber iterates for noisy data $y^\delta$ with $\|y^\delta - T x^\dagger\| \le \delta$ ($\delta > 0$).

1. **Noisy-data divergence (semi-convergence):** If $y^\delta \notin \mathcal{D}(T^\dagger)$, then $\lim_{k \to \infty} \|x_k^\delta\| = \infty$. In contrast, for any a priori stopping rule $k(\delta) \to \infty$ satisfying $\delta \sqrt{k(\delta)} \to 0$ as $\delta \to 0^+$, $\lim_{\delta \to 0^+} \sup_{\|y^\delta - T x^\dagger\| \le \delta} \|x_{k(\delta)}^\delta - x^\dagger\| = 0$ for every $x^\dagger \in (\ker T)^\perp$.
2. **Optimal rates without saturation:** For every smoothness exponent $\nu > 0$ (with no upper saturation ceiling) and every $x^\dagger \in \mathcal{X}_{\nu, E}$ ($E > 0$), stopping at $k(\delta) = \max\bigl(1, \lfloor c (E/\delta)^{2/(2\nu+1)} \rfloor\bigr)$ ($c > 0$) yields

$$
\|x_{k(\delta)}^\delta - x^\dagger\| = O\bigl(E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)}\bigr) \qquad (\delta \to 0^+).
$$

**Proof sketch.** If $(x_k^\delta)$ remained bounded along a subsequence, weak compactness would give a weak cluster point $x^*$ satisfying $T^* T x^* = T^* y^\delta$ (since $T^*(y^\delta - T x_k^\delta) = \omega^{-1}(x_{k+1}^\delta - x_k^\delta)$ tends to $0$), forcing $y^\delta \in \mathcal{D}(T^\dagger)$, a contradiction. The convergence and optimal rate follow directly from the spectral-filter error theorem with $\alpha = 1/k$, stability factor $\sqrt{\omega k}$, and infinite qualification $\nu_0 = \infty$.

## Depends on

- [Landweber iteration as a spectral filter and exact-data convergence](landweber-iteration-filter-and-exact-convergence.md)
- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Optimal convergence rates for spectral filter regularization](spectral-filter-optimal-convergence-rate.md)

## Proof depends on

- [Landweber iteration as a spectral filter and exact-data convergence](landweber-iteration-filter-and-exact-convergence.md)
- [Optimal convergence rates for spectral filter regularization](spectral-filter-optimal-convergence-rate.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 6.1.
- M. Hanke, A. Neubauer, and O. Scherzer, [*A convergence analysis of the Landweber iteration for nonlinear ill-posed problems*](https://doi.org/10.1007/s002110050158), Numer. Math. 72(1) (1995), 21–37.
