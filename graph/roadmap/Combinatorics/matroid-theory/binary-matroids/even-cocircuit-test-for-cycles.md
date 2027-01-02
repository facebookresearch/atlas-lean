# The even cocircuit test and Eulerian duality

Let $M$ be a matroid with finite ground set $E$. Suppose that vectors indexed by
$E$ over the two-element field $\mathbb F_2$ represent $M$: a subset of $E$ is
independent in $M$ exactly when its indexed vectors are linearly independent.
Write $M^*$ for the dual of $M$. A cocircuit of $M$ is a circuit of $M^*$.

A cycle is the union of a finite list of pairwise disjoint circuits, including the
empty union. For every $X\subseteq E$,

$$
X\text{ is a cycle of }M\quad\Longleftrightarrow\quad
|X\cap D|\text{ is even for every cocircuit }D\text{ of }M.
$$

A matroid is Eulerian if its whole ground set is a cycle, and bipartite if all its
circuits have even cardinality. Then $M$ is Eulerian if and only if $M^*$ is
bipartite, and $M$ is bipartite if and only if $M^*$ is Eulerian. These statements
include the empty ground set and require no connectedness assumption.

## Sources

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on binary matroids (not read; unverified).
- D. J. A. Welsh, "Euler and bipartite matroids", Journal of Combinatorial Theory 6 (1969) (not read; unverified).
