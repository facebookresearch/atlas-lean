# Divergence of gradient descent above the 2/L step-size threshold

If the step-size stability hypothesis $h \le 2/L$ is removed by taking $h = \frac{2}{L} + \varepsilon$ ($\varepsilon > 0$), gradient descent on the $L$-smooth convex quadratic $f(x) = \frac{L}{2}\|x\|^2$ amplifies errors by $1 + L\varepsilon > 1$ per step, so the $N$-step PEP worst-case value diverges exponentially to $+\infty$ as $N \to \infty$.

Let $H$ be a nonzero real Hilbert space, let $L > 0$, $R > 0$ ($D = R^2$), $\varepsilon > 0$, and set $h := \frac{2}{L} + \varepsilon > \frac{2}{L}$. Consider the quadratic function $f(x) := \frac{L}{2}\|x\|^2$, which belongs to $\mathcal{F}_{0, L}(H)$ with unique global minimizer $x_\star = 0$ and $f(x_\star) = 0$. Choose any $x_0 \in H$ with $\|x_0 - x_\star\| = R$. Then fixed-step gradient descent $x_{k+1} = x_k - h \nabla f(x_k) = (1 - hL) x_k$ satisfies $1 - hL = -(1 + L\varepsilon)$, hence for every $N \ge 1$,

$$
x_N = (-1)^N (1 + L\varepsilon)^N x_0, \qquad \|x_N - x_\star\| = (1 + L\varepsilon)^N R, \qquad f(x_N) - f(x_\star) = \frac{L}{2}(1 + L\varepsilon)^{2N} R^2.
$$

Consequently:

1. For every fixed $N \ge 1$, the $N$-step PEP worst-case objective gap satisfies $w(\text{GD}_h, \mathcal{F}_{0, L}, N, R^2) \ge \frac{L}{2}(1 + L\varepsilon)^{2N} R^2$, which already at $N = 1$ strictly exceeds both the initial gap $\frac{L}{2}R^2$ and the $h = 1/L$ exact bound $\frac{L}{6}R^2$.
2. As $N \to \infty$, both $\|x_N - x_\star\| \to +\infty$ and $w(\text{GD}_h, \mathcal{F}_{0, L}, N, R^2) \to +\infty$ exponentially, showing that the step-size bound $h \le 2/L$ (where the gradient step remains nonexpansive) is sharp for stability and that no uniform convergence bound or finite horizon-independent dual PEP certificate exists when $h > 2/L$.

## Depends on

- [The Performance Estimation Problem](performance-estimation-problem.md)
- [Exact one-step Drori–Teboulle PEP worst-case bound](exact-one-step-drori-teboulle-pep-value.md)
- [The gradient update of a convex smooth function is non-expansive](../../gradient-descent/norm-gradient-step-sub-le.md)

## Proof depends on

- [The Performance Estimation Problem](performance-estimation-problem.md)
- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)
- [The gradient update of a convex smooth function is non-expansive](../../gradient-descent/norm-gradient-step-sub-le.md)

## Sources

- Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018, Section 2.1.5, [doi:10.1007/978-3-319-91578-4](https://doi.org/10.1007/978-3-319-91578-4).
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 9.3, [book site](https://web.stanford.edu/~boyd/cvxbook/).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 4.1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
