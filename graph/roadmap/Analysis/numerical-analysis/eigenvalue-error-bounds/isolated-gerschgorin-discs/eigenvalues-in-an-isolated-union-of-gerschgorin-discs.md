# An isolated union of Gerschgorin discs holds as many eigenvalues as discs

Let $A=(a_{ij})$ be an $n\times n$ complex matrix with $n\ge1$, and for $1\le i\le n$ let

$$D_i=\left\{z\in\mathbb C: |z-a_{ii}|\le \sum_{j\ne i}|a_{ij}|\right\}.$$

Suppose that for a set $I\subseteq\{1,\ldots,n\}$ of $m$ indices the union $\bigcup_{i\in I}D_i$ is disjoint from every $D_j$ with $j\notin I$. Then the union contains exactly $m$ eigenvalues of $A$, counted with algebraic multiplicity. In particular, a disc disjoint from all the other discs contains exactly one eigenvalue.

Here $m$ counts indices, not distinct discs: two indices may give the same disc. For $m=0$ the union is empty and contains no eigenvalue; for $m=n$ the hypothesis holds vacuously and the union contains all $n$ eigenvalues.

## Depends on

None.

## Proof depends on

- [The diagonal-to-matrix homotopy keeps its eigenvalue count in an isolated union of discs](homotopy-keeps-its-eigenvalue-count-in-an-isolated-union.md)
- The eigenvalues of a diagonal matrix, counted with algebraic multiplicity, are its diagonal entries.

## Related topics

- [Gerschgorin's circle theorem](../gerschgorin-circle-theorem.md)
- [Eigenvalues on the boundary of the Gershgorin region](../../stationary-iterative-methods/taussky-boundary-theorem.md)

## Sources

- Y. Saad, [*Numerical Methods for Large Eigenvalue Problems*](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf), revised edition, SIAM, 2011, §3.4, Theorem 3.12, p. 78, with its proof and the case of an isolated single disc after the proof, p. 79.
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, Theorem 4 (2), pp. 622–623, the count for each connected component of the union of all discs, with Proposition 6 and its proof, pp. 623–624, comparing with the diagonal matrix $A(0)$, whose eigenvalues in a region are the diagonal entries there.
