# Order of a Runge–Kutta method

Let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) and write $\|A\|_\infty = \max_i \sum_j |a_{ij}|$. For $d \ge 1$, call a vector field $f : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ *admissible* if it is infinitely differentiable and Lipschitz continuous in the state: $\|f(t, u) - f(t, v)\|_\infty \le L \|u - v\|_\infty$ for all $t \in \mathbb{R}$ and $u, v \in \mathbb{R}^d$, with a constant $L \ge 0$. For an admissible $f$, a time $t_0 \in \mathbb{R}$ and a state $y_0 \in \mathbb{R}^d$:

- let $y$ be the solution of $y' = f(t, y)$, $y(t_0) = y_0$ (it is unique and defined on all of $\mathbb{R}$, since $f$ is continuous and Lipschitz in the state);
- for $0 \le h < h^\ast = 1/(\|A\|_\infty L)$, with $h^\ast = \infty$ when $\|A\|_\infty L = 0$, let $y_1(h)$ be the step from $(t_0, y_0)$ with step size $h$, built from the unique solution of the stage equations given by the [solvability of the stage equations](../solvability-of-the-runge-kutta-stage-equations.md);
- the *local error* is $y(t_0 + h) - y_1(h)$.

For an integer $p \ge 1$, the method *has order at least $p$* if for every $d \ge 1$, every admissible $f$, every $t_0$ and every $y_0$ there are constants $C \ge 0$ and $H$ with $0 < H < h^\ast$ such that

$$\|y(t_0 + h) - y_1(h)\|_\infty \le C\, h^{p + 1} \qquad \text{for all } 0 \le h \le H .$$

The constants may depend on $f$, $t_0$ and $y_0$. Having order at least $p$ implies having order at least $q$ for every $1 \le q \le p$. The *order* of the method is the largest $p$ for which it has order at least $p$; it is defined when the method has order at least $1$ and the set of such $p$ is bounded.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Solvability of the Runge–Kutta stage equations](../solvability-of-the-runge-kutta-stage-equations.md)

## Proof depends on

None.

## Related topics

- [Truncation per unit step](../../runge-kutta-methods/truncation.md): the truncation error of an explicit one-step method.

## Sources

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 1, "Explicit One-Step Methods": Remark 1.6, pp. 4–5 (an implicit one-step method can be treated as a one-step method through its increment function), Definition 1.8, p. 5 (the local error after one step started from the exact solution) and Definition 1.14, p. 7 (consistency order: the largest $p$ with local error at most $C h^{p+1}$, for right-hand sides continuous and Lipschitz in the state, with a constant that may depend on derivatives of the solution and of $f$). The class of infinitely differentiable fields, the maximum norm and the use of the stage solution of the solvability page are this definition's conventions. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_1.pdf>
- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, p. 37: for a sufficiently differentiable field the stages, and with them the step, depend smoothly on $h$, so the order theory of explicit methods carries over to implicit ones. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
