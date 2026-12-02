# Runge–Kutta methods preserving quadratic invariants

Let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](../implicit-runge-kutta-methods/runge-kutta-method.md) whose coefficients satisfy

$$b_i a_{ij} + b_j a_{ji} = b_i b_j \qquad \text{for all } i, j = 1, \dots, s .$$

Let $f : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ and let $C$ be a symmetric real $d \times d$ matrix with $y^{\mathsf T} C f(t, y) = 0$ for all $t$ and $y$, so that $Q(y) = y^{\mathsf T} C y$ is constant along every solution of $y' = f(t, y)$. Then for every $t_0$, $y_0$, $h$ and every solution of the stage equations, the step satisfies $Q(y_1) = Q(y_0)$.

With $k_i = f(t_0 + c_i h, g_i)$ one has $y_1 = y_0 + h \sum_i b_i k_i$ and $y_0 = g_i - h \sum_j a_{ij} k_j$, so

$$Q(y_1) - Q(y_0) = 2h \sum_i b_i\, g_i^{\mathsf T} C k_i + h^2 \sum_{i,j} (b_i b_j - b_i a_{ij} - b_j a_{ji})\, k_i^{\mathsf T} C k_j ,$$

and both sums vanish. The Gauss methods satisfy the condition. No consistent explicit method ($\sum_i b_i = 1$) does: for $i = j$ the condition reads $b_i^2 = 2 b_i a_{ii} = 0$, which forces $b = 0$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../implicit-runge-kutta-methods/runge-kutta-method.md)

## Proof depends on

## Sources

- D. Cohen, *Geometric numerical integration*, course summaries, summer semester 2012, summary of Chapter 3: Runge–Kutta methods whose coefficients satisfy $b_i a_{ij} + b_j a_{ji} = b_i b_j$ preserve quadratic invariants $y^{\mathsf T} C y$ with $C$ symmetric, and the Gauss collocation methods preserve them. <https://www.math.chalmers.se/~cohend/Teach/GeoSS12/z3.pdf>
- C. Wulff and M. Oliver, Approximate energy conservation of symplectic A-stable Runge–Kutta methods for Hamiltonian semilinear evolution equations, arXiv:1208.4479v1, 2012, Section 2, the Runge–Kutta form (2.2) and the condition $b_i a_{ij} + b_j a_{ji} - b_i b_j = 0$. <https://arxiv.org/abs/1208.4479v1>
