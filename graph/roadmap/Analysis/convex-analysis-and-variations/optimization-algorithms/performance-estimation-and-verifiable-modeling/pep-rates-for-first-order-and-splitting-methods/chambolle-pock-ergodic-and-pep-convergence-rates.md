# Ergodic and PEP convergence rates of Chambolle–Pock PDHG

Under the step-size condition $\tau \sigma \|K\|^2 < 1$ with $\theta = 1$, primal-first Chambolle–Pock PDHG contracts monotonically in the preconditioned $M$-metric, satisfies an $O(1/N)$ ergodic restricted primal-dual gap rate and $O(1/N)$ fixed-point residual decay, and accelerates to $O(1/N^2)$ or linear convergence under strong convexity.

Let $X, Y$ be finite-dimensional real inner-product spaces, let $K \colon X \to Y$ be linear, let $g \in \mathcal{F}_{0, \infty}(X)$ and $f \in \mathcal{F}_{0, \infty}(Y)$, and suppose the saddle-point Lagrangian $\mathcal{L}(x, y) = \langle K x, y \rangle + g(x) - f^*(y)$ admits a saddle point $(x^\star, y^\star)$. Let $\tau, \sigma > 0$ satisfy $\tau \sigma \|K\|^2 < 1$ (so $M \succ 0$) and run primal-first PDHG with $\theta = 1$.

**Metric contraction and residual decay:** In the $M$-norm $\|z\|_M^2 := \langle z, M z \rangle$, the preconditioned proximal-point operator $(I + M^{-1} T)^{-1}$ is firmly nonexpansive, so $\|z^{k+1} - z^\star\|_M^2 + \|z^{k+1} - z^k\|_M^2 \le \|z^k - z^\star\|_M^2$ for every $k \ge 0$, and because $\|z^{k+1} - z^k\|_M$ is nonincreasing, the last-iterate squared residual satisfies $\|z^N - z^{N-1}\|_M^2 \le \frac{1}{N}\|z^0 - z^\star\|_M^2$.

**Ergodic primal-dual gap rate:** For the Cesàro averages $\hat{x}_N := \frac{1}{N}\sum_{k=1}^N x^k$ and $\hat{y}_N := \frac{1}{N}\sum_{k=1}^N y^k$ and every pair $(x, y) \in X \times Y$ with $z = (x, y)$,

$$
\mathcal{L}(\hat{x}_N, y) - \mathcal{L}(x, \hat{y}_N) \le \frac{1}{2 N}\left(\frac{\|x - x^0\|^2}{\tau} + \frac{\|y - y^0\|^2}{\sigma} - 2\langle K(x - x^0), y - y^0 \rangle\right) = \frac{1}{2N}\|z - z^0\|_M^2.
$$

**Strong convexity regimes:** If $g$ is $\gamma_g$-strongly convex ($\gamma_g > 0$), adaptive step sizes $(\tau_k, \sigma_k, \theta_k)$ yield an $O(1/N^2)$ ergodic primal-dual gap rate; if both $g$ is $\gamma_g$-strongly convex and $f^*$ is $\gamma_{f^*}$-strongly convex ($\gamma_g, \gamma_{f^*} > 0$), constant parameters yield linear contraction of $\|z^k - z^\star\|_M^2$.

## Depends on

- [Chambolle–Pock primal-dual hybrid gradient algorithm](chambolle-pock-primal-dual-algorithm.md)
- [Exact interpolation conditions for maximally monotone operators](../function-and-operator-interpolation/monotone-operator-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Proof depends on

- [Chambolle–Pock primal-dual hybrid gradient algorithm](chambolle-pock-primal-dual-algorithm.md)
- [Firmly nonexpansive operators](../function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators/firmly-nonexpansive-operators.md)
- [Firm nonexpansiveness through the complementary operator](../function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators/firm-nonexpansiveness-through-the-complementary-operator.md)
- [Saddle points of the Lagrangian are primal–dual optimal pairs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/saddle-points-of-the-lagrangian.md)

## Sources

- A. Chambolle and T. Pock, "A first-order primal-dual algorithm for convex problems with applications to imaging," *Journal of Mathematical Imaging and Vision* 40(1):120–145, 2011, Theorems 1–3, [doi:10.1007/s10851-010-0251-1](https://doi.org/10.1007/s10851-010-0251-1).
- A. Chambolle and T. Pock, "On the ergodic convergence rates of a first-order primal–dual algorithm," *Mathematical Programming* 159(1–2):253–287, 2016, Theorem 1, [doi:10.1007/s10107-015-0957-3](https://doi.org/10.1007/s10107-015-0957-3).
- B. He and X. Yuan, "Convergence analysis of primal-dual algorithms for a saddle-point problem: from contraction perspective," *SIAM Journal on Imaging Sciences* 5(1):119–149, 2012, Theorem 5.1, [doi:10.1137/100814494](https://doi.org/10.1137/100814494).
