# Exact sublinear PEP rate of fixed-step gradient descent

For fixed-step gradient descent $x_{k+1} = x_k - h\nabla f(x_k)$ with $0 < h \le 1/L$ on $f \in \mathcal{F}_{0, L}(H)$ ($L > 0$), the exact $N$-step worst-case objective suboptimality is $\frac{L\|x_0 - x_\star\|^2}{4 N h L + 2}$, achieved on a one-dimensional Huber function and extending the $N = 1$ bound $\frac{L}{6}\|x_0 - x_\star\|^2$.

Let $H$ be a real Hilbert space, let $L > 0$, let $0 < h \le 1/L$, and let $N \ge 1$. For every $f \in \mathcal{F}_{0, L}(H)$ attaining its global minimum at $x_\star$ and every $x_0 \in H$, the iterates $x_{k+1} = x_k - h \nabla f(x_k)$ satisfy

$$
f(x_N) - f(x_\star) \le \frac{L \|x_0 - x_\star\|^2}{4 N h L + 2}.
$$

In particular, for the canonical step size $h = 1/L$,

$$
f(x_N) - f(x_\star) \le \frac{L \|x_0 - x_\star\|^2}{4 N + 2},
$$

recovering the exact one-step bound $\frac{L}{6}\|x_0 - x_\star\|^2$ at $N = 1$ and sharpening the classical $\frac{L\|x_0 - x_\star\|^2}{2N}$ estimate by an asymptotic factor of $2$. When $H \neq \{0\}$, exact equality is attained for every $N \ge 1$ and $0 < h \le 1/L$ by the one-dimensional Huber function with slope parameter $\alpha = \frac{L \|x_0 - x_\star\|}{2 N h L + 1}$, i.e., $f(x) = \frac{L}{2}x^2$ for $|x| \le \alpha/L$ and $f(x) = \alpha|x| - \frac{\alpha^2}{2L}$ for $|x| > \alpha/L$. The proof constructs explicit dual PEP multipliers on consecutive pairs $(k+1, k)$ and optimum pairs $(k, \star)$ (or telescopes a discrete potential function as in Teboulle–Vaisbourd 2023).

## Depends on

- [Exact one-step Drori–Teboulle PEP worst-case bound](../performance-estimation-semidefinite-framework/exact-one-step-drori-teboulle-pep-value.md)
- [Sublinear rate of gradient descent for smooth convex functions](../../gradient-descent/gradient-descent-convex-sublinear-rate.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Proof depends on

- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)
- [One-dimensional Huber extremal function for one-step gradient descent](../performance-estimation-semidefinite-framework/one-dimensional-huber-extremal-function-for-one-step-gd.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Theorem 3.1 and Conjecture 1, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- M. Teboulle and Y. Vaisbourd, "An elementary approach to tight worst case complexity analysis of gradient based methods," *Mathematical Programming* 201(1–2):63–96, 2023, Theorem 3, [doi:10.1007/s10107-022-01899-0](https://doi.org/10.1007/s10107-022-01899-0).
