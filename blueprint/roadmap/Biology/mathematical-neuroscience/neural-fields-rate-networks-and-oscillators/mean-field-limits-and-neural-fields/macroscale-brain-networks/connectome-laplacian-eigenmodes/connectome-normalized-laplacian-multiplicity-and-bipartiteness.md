# Connected-component multiplicity and bipartiteness of the normalized connectome Laplacian

For a weighted undirected structural connectome with positive nodal strengths, the zero-eigenvalue multiplicity of its symmetric normalized Laplacian equals the number of connected components, and the top eigenvalue hits $2$ if and only if some component is bipartite.

**Theorem.** Let $(V, W)$ be a weighted undirected connectome on $N \ge 2$ regions with symmetric nonnegative edge weights ($W_{ii} = 0$) and strictly positive nodal strengths $d_i = \sum_j W_{ij} > 0$, and let $\mathcal{L} = D^{-1/2}(D - W)D^{-1/2}$ be its symmetric normalized Laplacian with eigenvalues $0 = \lambda_1 \le \lambda_2 \le \dots \le \lambda_N \le 2$.

1. The geometric multiplicity $\dim\ker(\mathcal{L})$ equals the number of connected components of the positive-weight connectome graph; in particular, $\lambda_2 > 0$ if and only if $(V, W)$ is connected, in which case $u_1 = D^{1/2}\mathbf{1} / \sqrt{\sum_i d_i}$ spans $\ker(\mathcal{L})$.

2. The maximum eigenvalue attains the upper spectral bound $\lambda_N = 2$ if and only if at least one connected component of $(V, W)$ is bipartite (meaning its regions partition into two nonempty sets with all positive weights running strictly between them).

**Derivation.** Because $D^{-1/2}$ is invertible, $x \in \ker(\mathcal{L})$ iff $y = D^{-1/2} x \in \ker(L)$, so $\dim\ker(\mathcal{L}) = \dim\ker(L)$ equals the number of connected components by the combinatorial Laplacian rank-component identity. For the upper bound, setting $y = D^{-1/2} x$ gives

$$
2\|x\|_2^2 - x^\top\mathcal{L} x = \sum_{i < j} W_{ij}(y_i + y_j)^2 \ge 0,
$$

which vanishes for a nonzero vector $x$ if and only if $y_i = -y_j$ across every positive-weight edge with $y \not\equiv 0$; restricting $y$ to a single nontrivial connected component shows this holds if and only if at least one connected component is bipartite.

## Expansion

Statement prerequisites:

- [Normalized](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized.md)
- [Eigenvalues mem Icc](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/eigenvalues-mem-icc.md)
- [Normalized mul Vec scaled one](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-mul-vec-scaled-one.md)
- [Rank Laplacian add Card connected Compon](../../../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/rank-laplacian-add-card-connected-compon.md)
- [Laplacian eq endpoint](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/laplacian-eq-endpoint.md)
- [Normalized eigen eq iff](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-eigen-eq-iff.md)

Proof prerequisites:

- [Normalized](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized.md)
- [Eigenvalues mem Icc](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/eigenvalues-mem-icc.md)
- [Normalized mul Vec scaled one](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-mul-vec-scaled-one.md)
- [Rank Laplacian add Card connected Compon](../../../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/rank-laplacian-add-card-connected-compon.md)
- [Laplacian eq endpoint](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/laplacian-eq-endpoint.md)
- [Normalized eigen eq iff](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-eigen-eq-iff.md)

## Sources

- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92, AMS, 1997, Ch. 1, §1.2–1.4, Lemma 1.7. <https://doi.org/10.1090/cbms/092>
