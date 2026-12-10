# Optimal gradient-norm reduction via OGM-G

The gradient-norm Optimized Gradient Method (OGM-G) of Kim and Fessler achieves the exact worst-case bound $\|\nabla f(x_N)\|^2 \le \frac{2L(f(x_0) - f(x_\star))}{\theta_N^2} = O(1/N^2)$ on $\mathcal{F}_{0, L}(H)$, improving over the $O(1/N)$ gradient-norm rate of gradient descent and matching the minimax lower bound up to constants.

Let $H$ be a real Hilbert space, let $L > 0$, let $N \ge 1$, and let $f \in \mathcal{F}_{0, L}(H)$ attain its global minimum at $x_\star$. Define the reverse-indexed parameter sequence $(\tilde{\theta}_i)_{i=0}^{N}$ with $\tilde{\theta}_N = 1$, $\tilde{\theta}_i = \frac{1 + \sqrt{1 + 4\tilde{\theta}_{i+1}^2}}{2}$ for $1 \le i \le N - 1$, and $\tilde{\theta}_0 = \frac{1 + \sqrt{1 + 8\tilde{\theta}_1^2}}{2}$ (so $\tilde{\theta}_0 = \theta_N$). Starting from $y_0 = x_0 \in H$, the **OGM-G** iteration

$$
y_{i+1} := x_i - \frac{1}{L}\nabla f(x_i), \qquad x_{i+1} := y_{i+1} + \frac{(\tilde{\theta}_i - 1)(2\tilde{\theta}_{i+1} - 1)}{\tilde{\theta}_i(2\tilde{\theta}_i - 1)}(y_{i+1} - y_i) + \frac{2\tilde{\theta}_{i+1} - 1}{2\tilde{\theta}_i - 1}(y_{i+1} - x_i)
$$

for $0 \le i \le N - 1$ satisfies the exact PEP worst-case guarantee

$$
\|\nabla f(x_N)\|^2 \le \frac{2 L \bigl(f(x_0) - f(x_\star)\bigr)}{\tilde{\theta}_0^2} = \frac{2 L \bigl(f(x_0) - f(x_\star)\bigr)}{\theta_N^2} < \frac{4 L \bigl(f(x_0) - f(x_\star)\bigr)}{(N + 1)^2}.
$$

Notice that $\tilde{\theta}_i \ge 1$ ensures $2\tilde{\theta}_i - 1 \ge 1 > 0$, so every denominator is strictly positive. Proof follows by solving the dual PEP SDP with performance criterion $\mathcal{P} = \|\nabla f(x_N)\|^2$ and initial condition $f(x_0) - f(x_\star) \le R$, which is structurally dual to OGM's time-reversed parameter sequence.

## Depends on

- [Optimized Gradient Method (OGM)](optimized-gradient-method-definition.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Proof depends on

- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Sources

- D. Kim and J. A. Fessler, "Optimizing the efficiency of first-order methods for decreasing the gradient of smooth convex functions," *Journal of Optimization Theory and Applications* 188(1):192–219, 2021, Theorem 3.1, [doi:10.1007/s10957-020-01770-2](https://doi.org/10.1007/s10957-020-01770-2).
