# The Performance Estimation Problem

The Performance Estimation Problem (PEP) of Drori and Teboulle casts worst-case convergence analysis of an iterative method $\mathcal{M}$ over a function class $\mathcal{F}$ as an infinite-dimensional optimization problem maximizing an error metric subject to an initial bound $\mathcal{I} \le D$.

Let $d \ge 1$, let $\mathcal{F}$ be a class of functions on $\mathbb{R}^d$ (or a real Hilbert space $H$), let $\mathcal{M}$ be an $N$-step iterative algorithm generating iterates $x_1, \dots, x_N$ from $x_0$, let $\mathcal{P}$ be a performance criterion (such as $f(x_N) - f(x_\star)$, $\|x_N - x_\star\|^2$, or $\min_{0 \le k \le N} \|\nabla f(x_k)\|^2$), and let $\mathcal{I}$ be an initial condition functional bounded by a scalar $D > 0$ (for example, $\mathcal{I} = \|x_0 - x_\star\|^2$ with $D = R^2$ for an initial radius $R > 0$, or $\mathcal{I} = f(x_0) - f(x_\star)$ with $D = \Delta_0 > 0$). The **Performance Estimation Problem** is the infinite-dimensional supremum

$$
w(\mathcal{M}, \mathcal{F}, N, D, d) := \sup_{f \in \mathcal{F},\, x_0, x_\star \in \mathbb{R}^d} \bigl\{\, \mathcal{P}(x_0, \dots, x_N, x_\star, f) : 0 \in \partial f(x_\star),\; (x_1, \dots, x_N) = \mathcal{M}(f, x_0),\; \mathcal{I}(x_0, x_\star, f) \le D \,\bigr\}.
$$

When $\mathcal{P}$ and $\mathcal{I}$ are linear in the function values $f(x_i)$ and quadratic in the vectors $(x_i, g_i)$ (with $I = \{0, 1, \dots, N, \star\}$), the objective depends on the unknown function $f$ solely through the finite tuple of values and subgradients at the iterates and optimum. Any finite upper bound on $w(\mathcal{M}, \mathcal{F}, N, D, d)$ is a worst-case convergence guarantee for $\mathcal{M}$ on $\mathcal{F}$, and any feasible $(f, x_0, x_\star)$ attaining the supremum is a worst-case extremal instance.

## Depends on

- [Fixed-step linear first-order methods](fixed-step-first-order-method-class.md)
- [Exact interpolability by a function class](../function-and-operator-interpolation/function-class-interpolability.md)
- [Fermat's rule for convex functions](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/fermat-s-rule-for-convex-functions.md)

## Proof depends on

- [Fixed-step linear first-order methods](fixed-step-first-order-method-class.md)
- [Exact interpolability by a function class](../function-and-operator-interpolation/function-class-interpolability.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 2.1, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
