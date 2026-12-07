# Runge–Kutta methods preserving quadratic invariants

Let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](../implicit-runge-kutta-methods/runge-kutta-method.md) whose coefficients satisfy

$$b_i a_{ij} + b_j a_{ji} = b_i b_j \qquad \text{for all } i, j = 1, \dots, s .$$

Let $f : \mathbb{R}^d \to \mathbb{R}^d$ define the autonomous equation $y' = f(y)$, and let $C$ be a symmetric real $d \times d$ matrix with $y^{\mathsf T} C f(y) = 0$ for all $y$, so that $Q(y) = y^{\mathsf T} C y$ is a first integral, constant along every solution. Then for every $y_0$, every step $h$ and every solution $(g_1, \dots, g_s)$ of the stage equations $g_i = y_0 + h \sum_j a_{ij} f(g_j)$, the step $y_1 = y_0 + h \sum_i b_i f(g_i)$ satisfies $Q(y_1) = Q(y_0)$.

With $k_i = f(g_i)$ one has $y_1 = y_0 + h \sum_i b_i k_i$ and $y_0 = g_i - h \sum_j a_{ij} k_j$, so

$$Q(y_1) - Q(y_0) = 2h \sum_i b_i\, g_i^{\mathsf T} C k_i + h^2 \sum_{i,j} (b_i b_j - b_i a_{ij} - b_j a_{ji})\, k_i^{\mathsf T} C k_j ,$$

and both sums vanish.

## Remarks

The computation uses $f$ only through the values $k_i$, so, as a remark derived here and not stated in the cited sources, it also applies to a time-dependent field $f(t, y)$ with $y^{\mathsf T} C f(t, y) = 0$ for all $t$ and $y$, with $k_i = f(t_0 + c_i h, g_i)$ and any nodes $c$. The Gauss methods satisfy the condition; Süli states (Theorem 19, without proof) that they preserve quadratic first integrals. No consistent explicit method ($\sum_i b_i = 1$) does: for $i = j$ the condition reads $b_i^2 = 2 b_i a_{ii} = 0$, which forces $b = 0$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../implicit-runge-kutta-methods/runge-kutta-method.md)

## Proof depends on

## Sources

- D. Cohen, *Geometric numerical integration*, course summaries, summer semester 2012, summary of Chapter 3, for the autonomous problem $\dot y = f(y)$: Runge–Kutta methods whose coefficients satisfy $b_i a_{ij} + b_j a_{ji} = b_i b_j$ preserve quadratic invariants $y^{\mathsf T} C y$ with $C$ symmetric, and the Gauss collocation methods preserve them. <https://www.math.chalmers.se/~cohend/Teach/GeoSS12/z3.pdf>
- D. Cohen, *Geometric numerical integration*, course summaries, summer semester 2012, summary of Chapter 5: the Gauss collocation methods as examples of the condition. <https://www.math.chalmers.se/~cohend/Teach/GeoSS12/z5.pdf>
- E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*, lecture notes, Mathematical Institute, University of Oxford, version of 25 February 2022, Section 6, "Structure-preserving integrators": the autonomous equation (97), first integrals (Definition 17, Lemma 4), quadratic first integrals (Example 10) and Theorem 19 (Gauss-collocation methods preserve quadratic first integrals). <https://people.maths.ox.ac.uk/suli/nsde.pdf>
