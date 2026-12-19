# Consensus NMF for gene expression programs

Consensus NMF (cNMF) turns nonnegative counts $C_{im}$ of cells $i$ and genes $m$ into gene expression programs and their usages, from supplied outputs of random-seeded NMF and $k$-means.

1. **Scaled counts.** Choose distinct genes $j$ with positive sample standard deviation $\mathrm{SD}_j$ (the source takes the most over-dispersed genes) and divide their counts by that deviation, without centering: $X_{ij} = C_{ij} / \mathrm{SD}_j$.
2. **Replicates.** For each of $R$ seeds $s$, the NMF output supplies nonnegative factors $U^{(s)}$ (cells by $K$ programs) and $G^{(s)}$ (programs by genes) with nonzero program rows and squared Frobenius error $\lVert X - U^{(s)} G^{(s)} \rVert_F^2 \le \varepsilon_s$.
3. **Filtering.** Stack the $RK$ program rows, each normalized to unit $\ell_2$ norm, and keep exactly those whose mean distance to their $L$ nearest other rows is strictly below a threshold $\tau$, where $L = \rho R$ for some $0 < \rho \le 1$ (with $0 < L < RK$). Neighbours exclude the row itself and duplicate rows are kept.
4. **Consensus programs.** A supplied partition of the kept rows into $K$ nonempty clusters, with arithmetic centroids and every row assigned to a nearest centroid (ties allowed), gives for each cluster the gene-wise midpoint median of its rows (the mean of the two middle values for an even-sized cluster), normalized to unit $\ell_1$ mass; every median row must have positive mass.
5. **Usages.** For each cell $i$, fit nonnegative usages $U_{i1}, \dots, U_{iK}$ minimizing $\sum_j (X_{ij} - \sum_k U_{ik} P_{kj})^2$ over the nonnegative orthant, $P$ the consensus programs; each cell must overlap some consensus program, $\sum_j X_{ij} P_{kj} > 0$ for some $k$, so that its usages have positive mass, and they are normalized to fractions summing to $1$.
6. **Refit.** With these fractions $F$ fixed, refit each program on all genes $m$ by nonnegative least squares against transcripts per million, minimizing $\sum_i (\mathrm{TPM}_{im} - \sum_k F_{ik} G_{mk})^2$ over $G_m \ge 0$.
7. **Rank diagnostics.** For a supplied nearest-centroid partition, as in step 4, of all the stacked rows whose cluster medians have positive mass, and a nonnegative least-squares usage fit for its normalized programs, report the mean silhouette of the rows (undefined outside two or more occupied clusters and fewer clusters than rows) and the Frobenius reconstruction error. These are compared across candidate ranks $K$; no automatic choice of rank is prescribed.

The [result](result.md) consists of the usages, their fractions, the all-gene programs and the two diagnostics. Seeds and solver outputs are inputs: no distribution, convergence, uniqueness or global $k$-means optimum is asserted. The error bounds on the supplied factors and the positive-mass and overlap conditions are assumptions of this formulation, not guarantees of the source's solver, and so are the midpoint median of an even-sized cluster and the conventions for ties and neighbours.

## Remarks

The [existence of both nonnegative least-squares fits](../../exists-consensus-fit.md), when every cluster median has positive mass, is stated on its own page, as are the [unit $\ell_2$ norm of the stacked rows](../../norm-stacked.md) and the invariance of the [nearest-neighbour filter under relabelling and positive rescaling of the replicates' programs](../../density-relabel-rescale.md).

## Sources

- D. Kotliar, A. Veres, M. A. Nagy et al., "Identifying gene expression programs of cell-type identity and cellular activity with single-cell RNA-Seq", eLife 8 (2019), e43803, <https://doi.org/10.7554/eLife.43803> (PMC6639075). Materials and methods, consensus non-negative matrix factorization and choice of the number of components.
