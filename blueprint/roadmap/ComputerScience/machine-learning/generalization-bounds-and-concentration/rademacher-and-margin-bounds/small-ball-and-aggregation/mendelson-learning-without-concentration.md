# Learning without concentration under the small-ball condition

For squared-loss empirical risk minimization over a closed convex class $\mathcal{F}$ satisfying Mendelson's small-ball condition $Q_{\mathcal{F} - \mathcal{F}}(2\tau) > 0$, the $L^2$ estimation error satisfies $\|\hat{f} - f^*\|_{L^2} \le 2 \max\bigl(\alpha_N^*(\gamma, \delta/4),\, \beta_N^*(\tau Q(2\tau)/16)\bigr)$ without boundedness or exponential tails.

Let $N \ge 1$, let $(X_1, Y_1), \dots, (X_N, Y_N)$ be i.i.d. draws from $P$, let $\mathcal{F} \subseteq L^2(P_X)$ be a closed convex class with unique population risk minimizer $f^* \in \mathcal{F}$, and write $\xi = f^*(X) - Y$ for the residual. Fix $\tau > 0$ with $Q = Q_{\mathcal{F} - \mathcal{F}}(2\tau) > 0$ and fix $0 < \gamma < \tau^2 Q / 16$. Using independent Rademacher signs $\varepsilon_1, \dots, \varepsilon_N$, define the **small-ball quadratic fixed point** $\beta_N^*(\kappa)$ (Definition 2.1) and **multiplier complexity fixed point** $\alpha_N^*(\gamma, \delta)$ (Equation (2.2)) by

$$
\beta_N^*(\kappa) = \inf\left\{r > 0 : \mathbb{E}\left[\sup_{h \in \mathcal{F} - f^*,\; \|h\|_{L^2} \le r} \left|\frac{1}{N} \sum_{i=1}^N \varepsilon_i h(X_i)\right|\right] \le \kappa r\right\},
$$

$$
\alpha_N^*(\gamma, \delta) = \inf\left\{r > 0 : \mathbb{P}\left(\sup_{h \in \mathcal{F} - f^*,\; \|h\|_{L^2} \le r} \left|\frac{1}{\sqrt{N}} \sum_{i=1}^N \varepsilon_i \xi_i h(X_i)\right| \le \gamma \sqrt{N} r^2\right) \ge 1 - \delta\right\}.
$$

Then (Mendelson Theorem 3.1) for every $\delta \in (0, 1)$, with probability at least $1 - \delta - \exp(-N Q^2 / 2)$, any empirical risk minimizer $\hat{f} \in \arg\min_{f \in \mathcal{F}} \frac{1}{N} \sum_{i=1}^N (f(X_i) - Y_i)^2$ obeys

$$
\|\hat{f} - f^*\|_{L^2(P_X)} \le 2 \max\left(\alpha_N^*\bigl(\gamma, \delta / 4\bigr),\; \beta_N^*\left(\frac{\tau Q}{16}\right)\right).
$$

## Depends on

- [Mendelson's small-ball condition](mendelson-small-ball-condition.md)
- [Quadratic and multiplier decomposition of squared excess risk](quadratic-and-multiplier-excess-risk-decomposition.md)
- [Small-ball lower bound for the quadratic empirical process](small-ball-lower-bound-quadratic-process.md)

## Proof depends on

- [Quadratic and multiplier decomposition of squared excess risk](quadratic-and-multiplier-excess-risk-decomposition.md)
- [Small-ball lower bound for the quadratic empirical process](small-ball-lower-bound-quadratic-process.md)
- [Generic chaining bound](../../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/integral-i-sup-le-gamma-two.md)

## Expansion

A complete expansion develops Mendelson (2015, 2018) across three components:

1. **Star-shaped localization of the excess-risk criterion.** Use convexity of $\mathcal{F}$ to show that if $Q_N(f) > |M_N(f)|$ on the boundary sphere $\|f - f^*\|_{L^2} = r$, then $Q_N(f) + M_N(f) > 0$ for every $f \in \mathcal{F}$ with $\|f - f^*\|_{L^2} > r$.
2. **Small-ball quadratic domination and multiplier complexity.** Combine the small-ball lower bound at scale $r \ge \beta_N^*(\tau Q / 16)$ with the symmetrized multiplier probability bound at scale $r \ge \alpha_N^*(\gamma, \delta / 4)$ and evaluate $\alpha_N^*$ under finite $L_q$-moment assumptions via generic chaining.
3. **Extension to general convex losses.** Generalize the quadratic-plus-multiplier decomposition to smooth strongly convex losses following Mendelson (2018).

## Sources

- S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015), Article 21, 1–25, Definition 2.1, Equation (2.2), and Theorem 3.1. <https://doi.org/10.1145/2699439>
- S. Mendelson, *Learning without concentration for general loss functions*, Probability Theory and Related Fields 171 (2018), 459–502, Theorem 1.9. <https://doi.org/10.1007/s00440-017-0784-y>
