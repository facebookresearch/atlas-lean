# An isolated union of Gerschgorin discs holds as many eigenvalues as discs

Let $A=(a_{ij})$ be an $n\times n$ complex matrix with $n\ge1$, and for $1\le i\le n$ let

$$D_i=\left\{z\in\mathbb C: |z-a_{ii}|\le \sum_{j\ne i}|a_{ij}|\right\}.$$

Suppose that for a set $I\subseteq\{1,\ldots,n\}$ of $m$ indices the union $\bigcup_{i\in I}D_i$ is disjoint from every $D_j$ with $j\notin I$. Then the union contains exactly $m$ eigenvalues of $A$, counted with algebraic multiplicity. In particular, a disc disjoint from all the other discs contains exactly one eigenvalue.

## Depends on

None.

## Proof depends on

- [Gerschgorin's circle theorem](gerschgorin-circle-theorem.md)
- [Eigenvalue multisets depend continuously on the matrix](eigenvalue-multisets-depend-continuously-on-the-matrix.md)

## Expansion

Use the diagonal-to-matrix homotopy from the sources. Account for the containment of its discs in the original discs, the positive separation of distinct nonempty groups, and the preservation of the multiplicity count under small steps in the matching metric. Compare the resulting count with the diagonal matrix at the start of the homotopy. Handle an empty group or empty complement separately.

## Related topics

- [Eigenvalues on the boundary of the Gershgorin region](../stationary-iterative-methods/taussky-boundary-theorem.md)

## Sources

- Y. Saad, [*Numerical Methods for Large Eigenvalue Problems*](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf), revised edition, SIAM, 2011, §3.4, Theorems 3.11 and 3.12, including the case of an isolated single disc after the proof of Theorem 3.12.
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, Proposition 6, pp. 623–624, the multiplicity count using matching continuity on each connected Gerschgorin region.
