# Exact worst-case convergence rate of OGM beating Nesterov by a factor of two

For every $f \in \mathcal{F}_{0, L}(H)$ ($L > 0$) and horizon $N \ge 1$, the Optimized Gradient Method satisfies the exact worst-case bound $f(x_N) - f(x_\star) \le \frac{L\|x_0 - x_\star\|^2}{2\theta_N^2} < \frac{L\|x_0 - x_\star\|^2}{(N + 1)(N + 1 + \sqrt{2})}$, beating Nesterov's $\frac{2L\|x_0 - x_\star\|^2}{(N + 1)^2}$ rate by an asymptotic factor of exactly $2$.

Let $H$ be a real Hilbert space, let $L > 0$, let $N \ge 1$, and let $f \in \mathcal{F}_{0, L}(H)$ attain its global minimum at $x_\star$. Then the $N$-th iterate $x_N$ of Kim and Fessler's Optimized Gradient Method satisfies

$$
f(x_N) - f(x_\star) \le \frac{L \|x_0 - x_\star\|^2}{2 \theta_N^2}.
$$

Since $\theta_i \ge \frac{i + 2}{2}$ for all $0 \le i \le N - 1$ by induction and $\theta_N^2 = \theta_N + 2\theta_{N-1}^2$ with $\theta_N > \frac{N + 1}{\sqrt{2}}$, we have $2\theta_N^2 > (N + 1)(N + 1 + \sqrt{2}) > (N + 1)^2$ and asymptotically $2\theta_N^2 \sim N^2$, so

$$
f(x_N) - f(x_\star) < \frac{L \|x_0 - x_\star\|^2}{(N + 1)(N + 1 + \sqrt{2})} < \frac{L \|x_0 - x_\star\|^2}{(N + 1)^2}.
$$

Compared with Nesterov's classical fast gradient method rate $\frac{2L\|x_0 - x_\star\|^2}{(N + 1)^2}$, OGM achieves an exact factor-of-$2$ improvement in the leading constant for every large $N$. Moreover, the bound $\frac{L\|x_0 - x_\star\|^2}{2\theta_N^2}$ is **tight** when $H \neq \{0\}$, attained on a one-dimensional Huber function (at $N = 1$, $f(x_1) - f(x_\star) \le \frac{L}{8}\|x_0 - x_\star\|^2$ is attained on $f(x) = \frac{L}{2}x^2$). Proof: form the telescoping dual PEP combination with multipliers $\lambda_{i, i+1} = 2\theta_i^2$ and $\lambda_{i, \star} = 2\theta_i$ ($i < N$), $\lambda_{N, \star} = \theta_N$, whose quadratic slack matrix factors as a single rank-$1$ square $\frac{L}{2}\|x_0 - x_\star - \frac{2}{L}\sum_{i=0}^{N-1} \theta_i g_i - \frac{\theta_N}{L} g_N\|^2 \ge 0$.

## Depends on

- [Optimized Gradient Method (OGM)](optimized-gradient-method-definition.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)
- [Nesterov's $O(1/k^2)$ rate for accelerated gradient descent](../../accelerated-gradient-methods/nesterov-accelerated-rate.md)

## Proof depends on

- [Optimized Gradient Method (OGM)](optimized-gradient-method-definition.md)
- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Sources

- D. Kim and J. A. Fessler, "Optimized first-order methods for smooth convex minimization," *Mathematical Programming* 159(1–2):81–107, 2016, Theorem 2 and Theorem 3, [doi:10.1007/s10107-015-0949-3](https://doi.org/10.1007/s10107-015-0949-3).
