# Solvability of the Runge–Kutta stage equations

Let $f : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ be continuous and Lipschitz continuous in the state, $\|f(t, u) - f(t, v)\|_\infty \le L \|u - v\|_\infty$ for all $t \in \mathbb{R}$ and $u, v \in \mathbb{R}^d$, with a constant $L \ge 0$, and let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](runge-kutta-method.md). Write $\|A\|_\infty = \max_i \sum_j |a_{ij}|$. If the step $h$ satisfies

$$h \ge 0 \qquad \text{and} \qquad h\, \|A\|_\infty\, L < 1,$$

that is, $0 \le h < h^\ast = 1/(\|A\|_\infty L)$ with $h^\ast = \infty$ when $\|A\|_\infty L = 0$,

then for every $t_0 \in \mathbb{R}$ and $y_0 \in \mathbb{R}^d$ the stage equations $g_i = y_0 + h \sum_j a_{ij} f(t_0 + c_j h, g_j)$, $i = 1, \dots, s$, have exactly one solution $(g_1, \dots, g_s) \in (\mathbb{R}^d)^s$, and the fixed-point iteration $g^{(m+1)}_i = y_0 + h \sum_j a_{ij} f(t_0 + c_j h, g^{(m)}_j)$ converges to it from every starting family. So the step $y_1$ is well defined.

The map $F(g)_i = y_0 + h \sum_j a_{ij} f(t_0 + c_j h, g_j)$ on $(\mathbb{R}^d)^s$ with the norm $\max_i \|g_i\|_\infty$ satisfies $\|F(g) - F(\hat g)\| \le h\, \|A\|_\infty L\, \|g - \hat g\|$, so it is a contraction of the complete space $(\mathbb{R}^d)^s$, and the contraction mapping theorem gives the unique fixed point and the convergence of the iteration (in Mathlib, [ContractingWith.fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L276 "ContractingWith.fixedPoint"), [ContractingWith.fixedPoint_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L283 "ContractingWith.fixedPoint_unique") and [ContractingWith.tendsto_iterate_fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L302 "ContractingWith.tendsto_iterate_fixedPoint")).

## Remarks

The contraction argument uses only the completeness of the state space and the size of $|h|\,\|A\|_\infty L$; a direct consequence of the proof, not stated in the source, is that the same conclusion holds in any real Banach space, for a field Lipschitz in the state, and for steps of either sign with $|h|\,\|A\|_\infty L < 1$. The bound is far from sharp for stiff problems: for a linear field $f(t, y) = Gy$ it asks for $h\, \|A\|_\infty \|G\|_\infty < 1$, a restriction like the one stability imposes on explicit methods. It shows only that fixed-point iteration is a poor way to solve the stage equations of a stiff problem, for which Newton-type iterations are used instead.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](runge-kutta-method.md)

## Proof depends on

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, Theorem 3.8 and its proof, pp. 36–37: for $f$ continuous and Lipschitz in the state, the map (3.12) is a contraction in the maximum norm when $h < h^\ast = 1/(\|A\|_\infty L)$ (3.13), and the Banach fixed-point theorem gives the solvability of (3.10); the remark after the proof treats linear problems. The theorem itself is stated for a domain $\Omega$ and adds continuous dependence of the stages on $h$, which this page does not use; the page takes $\Omega = \mathbb{R} \times \mathbb{R}^d$. The contraction mapping theorem is Mathlib's, at the pinned revision: [ContractingWith.fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L276 "ContractingWith.fixedPoint"), [ContractingWith.fixedPoint_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L283 "ContractingWith.fixedPoint_unique") and [ContractingWith.tendsto_iterate_fixedPoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L302 "ContractingWith.tendsto_iterate_fixedPoint"). <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
