# Driving the artificial variables out of an optimal Phase I basis

Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$ with $b \ge 0$, inequalities between vectors being componentwise. Index the variables of the [Phase I auxiliary program](phase-i-auxiliary-program.md) of the system $Ax = b$, $x \ge 0$ by $1, \dots, n + m$, the index $n + i$ standing for the artificial variable $x^a_i$, so that its constraint matrix is $\tilde A = (A \; I)$ and its variables form a vector $z \in \mathbb{R}^{n+m}$. Let $B$ be a [feasible basis](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-feasible-basis.md) of the auxiliary program at whose basic solution the objective $w' = -\sum_{i=1}^m x^a_i$ takes the value $0$. Multiplying $\tilde A z = b$ by $\tilde A_B^{-1}$ gives its tableau, the rows

$$
z_k + \sum_{l \notin B} \bar a_{kl} z_l = \bar b_k \qquad (k \in B)
$$

of the [simplex dictionary](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md) of $B$, where $\bar a_{kl}$ and $\bar b_k$ are the entries of $\tilde A_B^{-1} \tilde A$ and $\tilde A_B^{-1} b$ in the row of $k$.

1. Every artificial variable is $0$ in the basic solution of $B$: $\bar b_k = 0$ for every basic index $k > n$.
2. If $k > n$ is basic and $\bar a_{kj} \ne 0$ for some nonbasic index $j \le n$ of an original variable, then pivoting on $\bar a_{kj}$, which need not be positive, gives the basis $(B \setminus \{k\}) \cup \{j\}$ of the auxiliary program, with the same basic solution and so again $w' = 0$.
3. If $k > n$ is basic and $\bar a_{kj} = 0$ for every nonbasic index $j \le n$, then row $k$ of the tableau is zero in the columns $1, \dots, n$ of the original variables, and its constraint is redundant: the row is deleted, and the other basic indices form a basis of the remaining rows.

Applying 2 or 3 to each basic artificial index in turn ends with a basis $B'$ made of indices of original variables only. Deleting the artificial columns from the remaining rows of the tableau gives a system $A'x = b'$ with the same solutions as $Ax = b$, of which $B'$ is a basis, and the basic solution of $B'$ is a basic feasible solution of $A'x = b'$, $x \ge 0$.

## Remarks

The source's claims beyond the statement above. Of the outcomes of the simplex method on the auxiliary program, the source states: "$w'$ is reduced to zero but some artificial variables remain in the basis. These artificial variables must be at zero level since, for this solution, $-w' = \sum_{i=1}^m x^a_i = 0$. Suppose that the $i$th variable ofthe basis is artificial. We may pivot on any nonzero (not necessarily positive) element $\bar a_{ij}$ of row $i$ corresponding to a non-artificial variable $x_j$. Since $\bar b_i = 0$, no change in the solution or in $w'$ will result. […] By repeating this for all artificial variables in the basis, we obtain a basis consisting only of original variables." and "We might be unsuccessful in driving one artificial variable out the basis if $\bar a_{ij} = 0$ for $j = 1, \ldots, n$. However, this means that we have arrived at a zero row in the original matrix by performing elementary row operations, implying that the constraint is redundant. We can delete this constraint and continue in phase II with a basis of lower dimension." (§2.5, outcome 3, p. LP-16), and, of a final basis of original variables: "we simply delete the columns corresponding to the artificial variables" (outcome 1, p. LP-15).

## Depends on

- [Phase I auxiliary program](phase-i-auxiliary-program.md)
- [Simplex dictionary, reduced costs, and pivot step](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md)
- [Is Feasible Basis](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-feasible-basis.md)
- [Elementary row operations and pivots preserve the solutions of a linear system](pivot-preserves-the-solutions-of-a-linear-system.md)

## Proof depends on

- [Elementary row operations and pivots preserve the solutions of a linear system](pivot-preserves-the-solutions-of-a-linear-system.md)

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", outcomes 1 and 3, pp. LP-15–LP-16; §2.1 for pivoting on a nonzero element, p. LP-5.
