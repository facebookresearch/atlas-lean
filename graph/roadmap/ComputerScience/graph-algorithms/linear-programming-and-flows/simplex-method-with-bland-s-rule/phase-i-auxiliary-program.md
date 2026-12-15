# Phase I auxiliary program

Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$ with $b \ge 0$, inequalities between vectors being componentwise. The *Phase I auxiliary program* of the system $Ax = b$, $x \ge 0$ has the variables $x \in \mathbb{R}^n$ and one *artificial variable* $x^a_i$ for each constraint $i = 1, \dots, m$, and is the linear program

$$
\max\; w' = -\sum_{i=1}^{m} x^a_i \quad \text{subject to} \quad A x + I x^a = b, \quad x \ge 0, \quad x^a \ge 0,
$$

where $I$ is the $m \times m$ identity matrix. On its feasible solutions the objective equals $-e^\top b + (e^\top A) x$, where $e \in \mathbb{R}^m$ is the vector of ones. The artificial variables form a [feasible basis](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-feasible-basis.md) of this standard-form program, in the sense of [Simplex dictionary, reduced costs, and pivot step](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md), and its basic solution is $x = 0$, $x^a = b$.

## Remarks

The source's claims beyond the statement above. "Consider a linear program in standard form with $b \ge 0$ (this latter restriction is without loss of generality since we may multiply some constraints by -1)." and, after adding "some artificial variables $\{x^a_i : i = 1, \ldots, m\}$" and minimizing $w = \sum_{i=1}^m x^a_i$ subject to $Ax + Ix^a = b$, $x \ge 0$, $x^a \ge 0$: "Changing the min $w$ by max $w' = -w$ and expressing the objective function in terms of the initial variables, we obtain: Max $w' = -e^T b + (e^T A)x$ […] where $e$ is a vector of 1's. We have artificially created a bfs, namely $x = 0$ and $x^a = b$." (§2.5, p. LP-15).

## Depends on

- [Simplex dictionary, reduced costs, and pivot step](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md)
- [Is Feasible Basis](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-feasible-basis.md)

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", p. LP-15.
