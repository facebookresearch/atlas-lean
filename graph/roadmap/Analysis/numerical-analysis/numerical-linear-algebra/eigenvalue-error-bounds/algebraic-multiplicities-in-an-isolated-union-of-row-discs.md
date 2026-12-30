# Algebraic multiplicities in an isolated union of row discs

Let $A=(a_{ij})$ be an $n\times n$ complex matrix with $n\ge 1$. Its Gerschgorin row discs are

$$D_i=\left\{z\in\mathbb C: |z-a_{ii}|\le \sum_{j\ne i}|a_{ij}|\right\},\qquad 1\le i\le n.$$

For $I\subseteq\{1,\ldots,n\}$, suppose $U=\bigcup_{i\in I}D_i$ is disjoint from every $D_j$ with $j\notin I$. Then $U$ contains exactly $|I|$ eigenvalues of $A$, counted with algebraic multiplicity. The union need not be connected, and coincident discs count once for each selected index.

For $I=\varnothing$ the count is zero. If $I$ contains every index, the count is $n$. In particular, a single disc disjoint from all the others contains exactly one eigenvalue, counted with algebraic multiplicity.

## Depends on

None.

## Proof depends on

- [Gerschgorin discs along the diagonal homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md)
- [Eigenvalue counts across separated disc groups](eigenvalue-counts-across-separated-disc-groups.md)
- [Gerschgorin's circle theorem](gerschgorin-circle-theorem.md)

## Related topics

- [Eigenvalues on the boundary of the Gershgorin region](../stationary-iterative-methods/taussky-boundary-theorem.md)

## Sources

- [Sources for the Gerschgorin disc count](README.md#sources-for-the-gerschgorin-disc-count)
