# Local manifold structure of rank-k matrices

Let $F$ be a real $n \times r$ matrix (rows and columns indexed by finite sets of sizes $n$ and $r$) of rank $k$, and put $d = k(n + r - k)$ and $c = (n - k)(r - k)$. Then there are a linear isomorphism $e \colon \mathbb{R}^{n \times r} \to \mathbb{R}^{d} \times \mathbb{R}^{c}$, an open set $U \subseteq \mathbb{R}^{d}$ containing the first component of $e(F)$, a map $g \colon \mathbb{R}^{d} \to \mathbb{R}^{c}$ that is $C^\infty$ on $U$, and a neighbourhood $V$ of $F$ such that

$$
V \cap \{M : \operatorname{rank} M \le k\} = V \cap \{M : \operatorname{rank} M = k\} = V \cap e^{-1}\{(x, g(x)) : x \in U\}.
$$

So near $F$ the matrices of rank at most $k$ are those of rank exactly $k$, and in the coordinates given by $e$ they form the graph of a smooth map: a smooth embedded submanifold of $\mathbb{R}^{n \times r}$ of dimension $k(n + r - k)$ and codimension $(n - k)(r - k)$. The cases $k = 0$ and $k = \min(n, r)$ are included.

## Related topics

- [Rank additivity for the Schur complement](../../../../LinearAlgebra/matrix-algebra/rank-of-block-matrices-and-the-fixed-rank-locus/rank-from-blocks-of-is-unit-det.md): for a block matrix $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ over a field with $\det A \ne 0$, its rank is the size of $A$ plus $\operatorname{rank}(D - CA^{-1}B)$.
- [Vanishing of the Schur complement and minimal rank on a block chart](../../../../LinearAlgebra/matrix-algebra/rank-of-block-matrices-and-the-fixed-rank-locus/rank-from-blocks-eq-card-iff.md): with $\det A \ne 0$, the block matrix has rank exactly the size of $A$ if and only if $D - CA^{-1}B = 0$.
- [Dimension of the normal space to the rank-k locus](../../../../LinearAlgebra/matrix-algebra/rank-of-block-matrices-and-the-fixed-rank-locus/finrank-normal-space.md): for a matrix $F$ of rank $k$, the normal space $\{Y : F^{\top} Y = 0,\ Y F^{\top} = 0\}$ has dimension $(n - k)(r - k)$.
- [Tangent and normal dimensions for rank-one 2 × 2 matrices](../../../../LinearAlgebra/matrix-algebra/rank-of-block-matrices-and-the-fixed-rank-locus/finrank-normal-space-tangent-space-two-t.md): for a rank-one $2 \times 2$ matrix the normal space has dimension $1$ and the tangent space dimension $3$.

## Sources

- E. Harney, N. Patterson, D. Reich and J. Wakeley, *Assessing the performance of qpAdm: a statistical tool for studying population admixture*, Genetics 217(4) (2021), iyaa045, <https://pmc.ncbi.nlm.nih.gov/articles/PMC8049561/> (rank of f4 matrices; background).
