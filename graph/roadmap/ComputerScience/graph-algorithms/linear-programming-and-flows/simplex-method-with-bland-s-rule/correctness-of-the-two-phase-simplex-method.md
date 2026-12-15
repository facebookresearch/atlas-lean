# Correctness of the two-phase simplex method with Bland's rule

Let $A$ be a real $m \times n$ matrix, $b \in \mathbb{R}^m$ and $c \in \mathbb{R}^n$, inequalities between vectors being componentwise, and let $(P)$ be the linear program

$$
\max\; c^\top x \quad \text{subject to} \quad A x = b, \quad x \ge 0.
$$

For a standard-form program of this shape whose constraint matrix has full row rank, bases, basic solutions, reduced costs $\bar c_j$ and pivot columns $d = A_B^{-1} A_j$ are as on [Simplex dictionary, reduced costs, and pivot step](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md), [feasible bases](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-feasible-basis.md) are those with $A_B^{-1} b \ge 0$, and the rows that attain the minimum ratio are the [leaving indices](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-leaving-index.md). The *simplex method with Bland's rule* starts at a feasible basis and repeats the following step at the current basis $B$. If $\bar c_j \le 0$ for every nonbasic index $j$, it stops. Otherwise let $j$ be the smallest nonbasic index with $\bar c_j > 0$. If $d \le 0$, it stops and reports that the program is unbounded. Otherwise $j$ enters the basis, and the smallest basic index whose row attains the minimum ratio leaves it.

The *two-phase simplex method with Bland's rule* solves $(P)$ as follows.

1. It multiplies by $-1$ each equation of $Ax = b$ whose right-hand side is negative, an elementary row operation as on [Elementary row operations and pivots preserve the solutions of a linear system](pivot-preserves-the-solutions-of-a-linear-system.md); this gives a system $\hat A x = \hat b$ with the same solutions and $\hat b \ge 0$.
2. Phase I runs the simplex method with Bland's rule on the [Phase I auxiliary program](phase-i-auxiliary-program.md) of $\hat A x = \hat b$, $x \ge 0$, which maximizes $w' = -\sum_{i=1}^m x^a_i$, with its variables numbered $1, \dots, n + m$, the original variables first and the artificial variable $x^a_i$ as variable $n + i$, starting at the basis formed by the artificial variables.
3. If $w' < 0$ at the basis where Phase I stops, the method reports that $(P)$ is infeasible. If $w' = 0$ there, it drives the artificial variables out of that basis and deletes the redundant constraints, as on [Driving the artificial variables out of an optimal Phase I basis](driving-artificial-variables-out-of-the-basis.md), which gives a system $A'x = b'$ with the same solutions as $\hat A x = \hat b$ and a feasible basis $B'$ of it made of original variables.
4. Phase II runs the simplex method with Bland's rule on the program of maximizing $c^\top x$ subject to $A'x = b'$ and $x \ge 0$, starting at $B'$. If it stops without reporting unboundedness, at a basis $B$, the method returns the basic solution $x^B$.

Then neither phase cycles, that is, no basis occurs twice in either phase; each phase stops after finitely many pivots; and Phase I stops at a basis with $\bar c_j \le 0$ for every nonbasic $j$, whose basic solution is an optimal solution of the auxiliary program. If the method reports that $(P)$ is infeasible, no $x \ge 0$ satisfies $Ax = b$. If Phase II reports that $(P)$ is unbounded, $c^\top x$ is unbounded above on the feasible solutions of $(P)$. If the method returns $x^B$, the final basis $B$ has $\bar c_j \le 0$ for every nonbasic $j$, and $x^B$ is an optimal solution of $(P)$ and a basic feasible solution of $A'x = b'$, $x \ge 0$.

## Remarks

The source's claims beyond the statement above. Of degenerate programs, the source states: "a subsequence of bases might repeat implying the nontermination of the method. This phenomenon is called cycling." (§2.4, p. LP-12); of the pivoting rules: "There are two rules that avoid cycling: the lexicographic rule and Bland's rule" and "**Theorem 2.2.** The simplex method with Bland's anticycling pivoting rule terminates after a finite number of iterations." (§2.4.2, p. LP-14); and of Phase I: "Consider a linear program in standard form with $b \ge 0$ (this latter restriction is without loss of generality since we may multiply some constraints by -1)." and "We now use the simplex method as described in the previous section. There are three possible outcomes." (§2.5, p. LP-15).

## Depends on

- [Simplex dictionary, reduced costs, and pivot step](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md)
- [Is Feasible Basis](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-feasible-basis.md)
- [Is Leaving Index](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-leaving-index.md)
- [Elementary row operations and pivots preserve the solutions of a linear system](pivot-preserves-the-solutions-of-a-linear-system.md)
- [Phase I auxiliary program](phase-i-auxiliary-program.md)
- [Driving the artificial variables out of an optimal Phase I basis](driving-artificial-variables-out-of-the-basis.md)

## Proof depends on

- [Bland's anti-cycling theorem for the simplex method](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/bland-anti-cycling-theorem.md): both phases stop after finitely many pivots, at an optimal basis or with an unboundedness certificate.
- [Simplex optimality, unboundedness, and improvement criteria](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-optimality-and-unboundedness-criteria.md): the final basis of each phase certifies optimality or unboundedness.
- [Elementary row operations and pivots preserve the solutions of a linear system](pivot-preserves-the-solutions-of-a-linear-system.md): the sign changes of step 1.
- [A negative Phase I optimum shows infeasibility](negative-phase-i-optimum-shows-infeasibility.md)
- [Driving the artificial variables out of an optimal Phase I basis](driving-artificial-variables-out-of-the-basis.md)

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>: §2.3 "Detailed Description of Phase II", steps 2 (optimality) and 4 (unboundedness), p. LP-11, with the justifications on pp. LP-9–LP-10; §2.4 "Convergence of the Simplex Method" and §2.4.2 "Bland's Anticycling Rule" with Theorem 2.2, pp. LP-12–LP-14; §2.5 "Phase I of the Simplex Method", pp. LP-15–LP-16; §2.1 for elementary row operations, p. LP-5.
