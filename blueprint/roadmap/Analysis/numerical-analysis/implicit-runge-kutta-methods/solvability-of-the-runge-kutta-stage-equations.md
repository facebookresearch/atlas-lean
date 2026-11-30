# Solvability of the Runge–Kutta stage equations

Let $E$ be a real Banach space, let $f : \mathbb{R} \times E \to E$ satisfy $\|f(t, u) - f(t, v)\| \le L \|u - v\|$ for all $t \in \mathbb{R}$ and $u, v \in E$, with a constant $L \ge 0$, and let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](runge-kutta-method.md). Write $\|A\|_\infty = \max_i \sum_j |a_{ij}|$. If $h \in \mathbb{R}$ satisfies

$$|h|\, \|A\|_\infty\, L < 1,$$

then for every $t_0 \in \mathbb{R}$ and $y_0 \in E$ the stage equations $g_i = y_0 + h \sum_j a_{ij} f(t_0 + c_j h, g_j)$, $i = 1, \dots, s$, have exactly one solution $(g_1, \dots, g_s) \in E^s$, and the fixed-point iteration $g^{(m+1)}_i = y_0 + h \sum_j a_{ij} f(t_0 + c_j h, g^{(m)}_j)$ converges to it from every starting family. So the step $y_1$ is well defined.

The map $F(g)_i = y_0 + h \sum_j a_{ij} f(t_0 + c_j h, g_j)$ on $E^s$ with the norm $\max_i \|g_i\|$ satisfies $\|F(g) - F(\hat g)\| \le |h|\, \|A\|_\infty L\, \|g - \hat g\|$, so it is a contraction of the complete space $E^s$, and the contraction mapping theorem gives the unique fixed point and the convergence of the iteration (in Mathlib, [ContractingWith.fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L276 "ContractingWith.fixedPoint"), [ContractingWith.fixedPoint_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L283 "ContractingWith.fixedPoint_unique") and [ContractingWith.tendsto_iterate_fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L302 "ContractingWith.tendsto_iterate_fixedPoint")).

The bound is far from sharp for stiff problems: for a linear field $f(t, y) = Gy$ it asks for $|h| < 1/(\|A\|_\infty \|G\|)$, a restriction like the one stability imposes on explicit methods. It shows only that fixed-point iteration is a poor way to solve the stage equations of a stiff problem, for which Newton-type iterations are used instead.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](runge-kutta-method.md)

## Proof depends on

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, Theorem 3.8 and its proof (the contraction estimate and the step-size bound (3.13)), and the remark after the proof on linear problems. The source states the result for $0 \le h < h^\ast$ with $f$ Lipschitz on a domain $\Omega$ and adds continuous dependence of the stages on $h$; the contraction step of its proof gives the global statement here, for steps of either sign. The contraction mapping theorem used is Mathlib's, at the pinned revision: [ContractingWith.fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L276 "ContractingWith.fixedPoint"), [ContractingWith.fixedPoint_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L283 "ContractingWith.fixedPoint_unique") and [ContractingWith.tendsto_iterate_fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L302 "ContractingWith.tendsto_iterate_fixedPoint"). <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
