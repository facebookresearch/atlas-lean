# Research frontier: strongly polynomial linear programming

Part of [Mathematical methods for economics and computation](README.md). **Status as of 4 December 2026.** This note is separate from the course's results. It states an open problem, records what is known from the cited sources, and marks the one special case that Atlas checks. Nothing here claims a general algorithm.

## The question

*Smale's formulation.* Problem 9 of S. Smale, Mathematical problems for the next century, *The Mathematical Intelligencer* 20(2) (1998), 7–15, asks for a polynomial-time algorithm *over the real numbers*, in the Blum–Shub–Smale model, that decides whether a linear system of inequalities $Ax \ge b$ is feasible. Inputs are real numbers, and time is counted in arithmetic operations and comparisons as a function of the dimensions only.

*A related rational formulation.* The version usually studied for exact algorithms, and the one this course's programs fit, is not Smale's wording but a related optimization problem with rational data:

- **Input model.** Every instance of $\max\{c \cdot x : Ax \le b,\ x \ge 0\}$ with $A \in \mathbb{Q}^{m \times n}$, $b \in \mathbb{Q}^m$, $c \in \mathbb{Q}^n$, each rational given as a numerator–denominator pair of integers in binary.
- **Output.** An exact optimal solution, or a correct report that the program is infeasible, or a correct report that it is unbounded.
- **Strongly polynomial.** The number of arithmetic operations ($+, -, \times, /$) and comparisons is bounded by a polynomial in $m$ and $n$ alone, independent of the bit lengths of the data; and every number computed has bit length polynomial in the encoding length of the input.

Dadush, Koh, Natura, Olver and Végh ([arXiv:2610.26073v1](https://arxiv.org/html/2610.26073v1), 19 October 2026, §1 and §1.1) describe both models: the real-number model of Smale's question and the Turing-model definition above, under which a strongly polynomial algorithm performs $\mathrm{poly}(m, n)$ arithmetic operations and comparisons on numbers of polynomially bounded size, equivalently runs in polynomial time on the real RAM and in polynomial space. They state that finding a strongly polynomial algorithm for linear programming remains an outstanding open question.

## What is known, with its exact scope

- *Weakly polynomial algorithms.* The ellipsoid method (Khachiyan, 1979) and interior-point methods (from Karmarkar, 1984) solve rational linear programs in time polynomial in the *encoding length*. Their operation counts grow with the bit lengths of $A$, $b$ and $c$, so they are not strongly polynomial. The roadmap records this as a planned page, [Linear programs are solvable in polynomial time](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md).
- *Tardos.* É. Tardos, A strongly polynomial algorithm to solve combinatorial linear programs, *Operations Research* 34(2) (1986), 250–256: for an integer constraint matrix, the number of arithmetic operations depends on the dimensions and the encoding size of $A$, but not on the encoding sizes of $b$ or $c$. This is strongly polynomial when the entries of $A$ are polynomially bounded, as in many combinatorial programs; it is not a strongly polynomial algorithm for general $A$.
- *Two nonzeros per row or column.* D. Dadush, Z. K. Koh, B. Natura, N. Olver and L. A. Végh, A strongly polynomial algorithm for linear programs with at most two nonzero entries per row or column, in *Proceedings of the 56th ACM Symposium on Theory of Computing* (STOC 2024): a deterministic strongly polynomial algorithm for the minimum-cost generalized flow problem and for primal–dual pairs whose dual has at most two variables per inequality. The full argument is in two journal papers; arXiv:2610.26073v1 contains the initialization framework and the bit-complexity arguments (its Theorem 1.1 restates the result).
- *Lower bounds for path-following methods.* The same §1 cites constructions of parametric families of linear programs on which no path-following interior-point method is strongly polynomial. These rule out one family of methods, not all algorithms.

## The checked special case

One nonnegative bounded variable: maximize $c\,x$ subject to $0 \le x \le u$. If $u < 0$ the program is infeasible. If $u \ge 0$, the point

$$x^* = \begin{cases} u & \text{if } c \ge 0, \\ 0 & \text{if } c < 0 \end{cases}$$

is optimal, with value $\max(c u, 0)$; when $c = 0$ every feasible point is optimal. The rule uses one comparison of $c$ with $0$ and one of $u$ with $0$, whatever the bit lengths of $c$ and $u$, and the program is never unbounded.

Kernel-checked in `MathlibExt.Geometry.LinearProgramming.OneVariableBox` ([source](../../../MathlibExt/Geometry/LinearProgramming/OneVariableBox.lean)): `boxArgmax` (the sign rule, over any linearly ordered field, rationals included), `boxArgmax_mem_Icc`, `isMaxOn_boxArgmax`, `mul_boxArgmax` (the optimal value), `isMaxOn_Icc_iff` (every optimal point, including the cases $c = 0$ and $u = 0$), and `boxLP`, `feasible_boxLP`, `isMaxOn_boxLP`, `feasible_boxLP_eq_empty` (the same statements for the `LinearProgram 1 1` with matrix $(1)$, right-hand side $u$ and objective $c$; infeasibility for $u < 0$ comes from Mathlib's `Set.Icc_eq_empty_of_lt`). Tests in [MathlibExtTest/Geometry/LinearProgramming/OneVariableBox.lean](../../../MathlibExtTest/Geometry/LinearProgramming/OneVariableBox.lean): `boxArgmax_rat`, `warmup`, `transfer`, `zero_coefficient`, `zero_upper_bound`, `wrong_endpoint` and `infeasible`.

**What is checked and what is not.** The kernel checks correctness: the sign rule returns an optimal point, or the program is infeasible. The operation count above is read off the definition; no Lean statement counts operations or bounds bit lengths for this case. The case says nothing about two or more variables, about unbounded programs, or about any general algorithm.

## Exercises

**Warm-up.** Apply the rule to $\max 3x$ subject to $0 \le x \le 5$, and to $\max -2x$ subject to the same box.

*Solution.* $c = 3 \ge 0$ gives $x^* = 5$ with value $15$; $c = -2 < 0$ gives $x^* = 0$ with value $0$. These are the tests `warmup` and `transfer`.

**Transfer.** Two independent boxes: maximize $c_1 x_1 + c_2 x_2$ subject to $0 \le x_1 \le u_1$ and $0 \le x_2 \le u_2$. Give a rule and say why it does not suggest a strongly polynomial algorithm for general programs.

*Solution.* The objective and the constraints separate, so apply the one-variable rule to each coordinate: $2$ comparisons for the signs and $2$ for feasibility, $O(n)$ for $n$ boxes. The argument depends on the constraint matrix being the identity, where no constraint couples two variables. A single constraint such as $x_1 + x_2 \le 1$ already couples them, and general programs can couple all variables. The coordinate-by-coordinate argument no longer applies.
