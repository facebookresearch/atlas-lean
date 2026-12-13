# Optimized Gradient Method (OGM)

The Optimized Gradient Method (OGM) of Kim and Fessler is a fixed-step first-order method for $L$-smooth convex minimization derived from the Drori–Teboulle dual PEP relaxation, adding an extra gradient-correction term and a terminal recurrence $\theta_N^2 - \theta_N = 2\theta_{N-1}^2$ with a doubled coefficient on $\theta_{N-1}^2$.

Let $H$ be a real Hilbert space, let $L > 0$, let $N \ge 1$ be a prescribed iteration budget, and let $f \in \mathcal{F}_{0, L}(H)$. Define the positive scalar sequence $(\theta_i)_{i=0}^{N}$ recursively by

$$
\theta_0 := 1, \qquad \theta_{i+1} := \frac{1 + \sqrt{1 + 4\theta_i^2}}{2} \quad (0 \le i \le N - 2), \qquad \theta_N := \frac{1 + \sqrt{1 + 8\theta_{N-1}^2}}{2}.
$$

Starting from $y_0 = x_0 \in H$, the **Optimized Gradient Method (OGM)** generates iterates $(y_i, x_i)_{i=1}^{N}$ via

$$
y_{i+1} := x_i - \frac{1}{L}\nabla f(x_i), \qquad x_{i+1} := y_{i+1} + \frac{\theta_i - 1}{\theta_{i+1}}(y_{i+1} - y_i) + \frac{\theta_i}{\theta_{i+1}}(y_{i+1} - x_i) \qquad (0 \le i \le N - 1),
$$

and outputs the final secondary iterate $x_N$ (not $y_N$). Compared with Nesterov's fast gradient method, OGM introduces the additional over-relaxation term $\frac{\theta_i}{\theta_{i+1}}(y_{i+1} - x_i) = -\frac{\theta_i}{L \theta_{i+1}}\nabla f(x_i)$ and modifies the final parameter identity from $\theta_i^2 - \theta_i = \theta_{i-1}^2$ to $\theta_N^2 - \theta_N = 2\theta_{N-1}^2$. At $N = 1$, $\theta_0 = 1$ and $\theta_1 = 2$, yielding $x_1 = x_0 - \frac{3}{2L}\nabla f(x_0)$.

## Depends on

- [Fixed-step linear first-order methods](../performance-estimation-semidefinite-framework/fixed-step-first-order-method-class.md)
- [Nesterov's accelerated gradient method for smooth convex functions](../../accelerated-gradient-methods/nesterov-accelerated-gradient-method.md)

## Proof depends on

- [Fixed-step linear first-order methods](../performance-estimation-semidefinite-framework/fixed-step-first-order-method-class.md)
- [Nesterov's accelerated gradient method for smooth convex functions](../../accelerated-gradient-methods/nesterov-accelerated-gradient-method.md)

## Sources

- D. Kim and J. A. Fessler, "Optimized first-order methods for smooth convex minimization," *Mathematical Programming* 159(1–2):81–107, 2016, Section 4 and Algorithm OGM, [doi:10.1007/s10107-015-0949-3](https://doi.org/10.1007/s10107-015-0949-3).
- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 4, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
