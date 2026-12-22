# Connected-component multiplicity and bipartiteness of the normalized connectome Laplacian

For a weighted undirected structural connectome with positive nodal strengths, the zero-eigenvalue multiplicity of its symmetric normalized Laplacian equals the number of connected components, and the largest eigenvalue equals $2$ if and only if some component is bipartite.

**Theorem.** Let $(V, W)$ be a weighted undirected connectome on $N \ge 2$ regions with symmetric nonnegative edge weights ($W_{ii} = 0$) and strictly positive nodal strengths $d_i = \sum_j W_{ij} > 0$, and let $\mathcal{L} = D^{-1/2}(D - W)D^{-1/2}$ be its symmetric normalized Laplacian with eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_N$.

1. The geometric multiplicity $\dim\ker(\mathcal{L})$ equals the number of connected components of the positive-weight connectome graph; in particular, $\lambda_2 > 0$ if and only if $(V, W)$ is connected, in which case $u_1 = D^{1/2}\mathbf{1} / \sqrt{\sum_i d_i}$ spans $\ker(\mathcal{L})$.

2. The largest eigenvalue equals $2$, $\lambda_N = 2$, if and only if at least one connected component of $(V, W)$ is bipartite (meaning its regions partition into two nonempty sets with all positive weights running strictly between them).

## Related topics

- [Eigenvalues mem Icc](../../../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/eigenvalues-mem-icc.md)
- [Exists eigenvalue zero](../../../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/exists-eigenvalue-zero.md)

## Sources

- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92, AMS, 1997, Ch. 1, §1.2–1.4, Lemma 1.7. <https://doi.org/10.1090/cbms/092>
