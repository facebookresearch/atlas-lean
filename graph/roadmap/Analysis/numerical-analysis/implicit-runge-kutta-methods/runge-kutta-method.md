# Runge–Kutta method with a general Butcher tableau

An *$s$-stage Runge–Kutta method* is given by a *Butcher tableau*: a real $s \times s$ matrix $A = (a_{ij})$, a weight vector $b = (b_1, \dots, b_s)$ and a node vector $c = (c_1, \dots, c_s)$, all real. Let $E$ be a real normed space and $f : \mathbb{R} \times E \to E$ a vector field. For a time $t_0$, a state $y_0 \in E$ and a step $h \in \mathbb{R}$, a family $(g_1, \dots, g_s) \in E^s$ *solves the stage equations* if

$$g_i = y_0 + h \sum_{j=1}^{s} a_{ij}\, f(t_0 + c_j h, g_j), \qquad i = 1, \dots, s,$$

and the *step* associated with such a solution is

$$y_1 = y_0 + h \sum_{i=1}^{s} b_i\, f(t_0 + c_i h, g_i).$$

The method is *explicit* if $A$ is strictly lower triangular ($a_{ij} = 0$ for $j \ge i$), *implicit* otherwise; an implicit method is *diagonally implicit* if $A$ is lower triangular and *fully implicit* if it is not. For an explicit method the stage equations are solved row by row and have exactly one solution for every $h$; in general they may have none or several, and the definition attaches a step to each solution. The vector $e = (1, \dots, 1)$ enters two standard conditions: $b^{\mathsf T} e = 1$ (consistency), and $c = Ae$. A consistent method with $c = Ae$ is invariant under autonomization: it treats a time-dependent field the same way as its autonomous form. Consistency is also necessary for this, since the time component of the autonomous form advances by $h\, b^{\mathsf T} e$.

Examples are the implicit Euler method ($s = 1$, $A = (1)$, $b = (1)$, $c = (1)$), the implicit midpoint rule ($A = (1/2)$, $b = (1)$, $c = (1/2)$) and the implicit trapezoidal rule ($s = 2$, $a_{11} = a_{12} = 0$, $a_{21} = a_{22} = 1/2$, $b = (1/2, 1/2)$, $c = (0, 1)$).

The source states the definition for $E = \mathbb{R}^d$, with the stage derivatives $k_i = f(t_0 + c_i h, g_i)$ as unknowns; the two formulations have the same solutions, and the formulas are unchanged in a normed space.

## Depends on

## Proof depends on

## Related topics

- [Explicit Runge–Kutta method](../runge-kutta-methods/explicit-rk.md): the strictly lower-triangular case, where the nodes are taken to be the row sums of the tableau.
- [The θ-method](../euler-method/is-theta-method-run.md): the implicit Euler method and the trapezoidal rule are its members $\theta = 1$ and $\theta = 1/2$.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, Definition 3.7, the Butcher tableau and the three examples after it, the fixed-point form (3.10)–(3.11), and, after Theorem 3.8, the consistency condition $b^{\mathsf T} e = 1$ and the condition $c = Ae$ for invariance under autonomization. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
