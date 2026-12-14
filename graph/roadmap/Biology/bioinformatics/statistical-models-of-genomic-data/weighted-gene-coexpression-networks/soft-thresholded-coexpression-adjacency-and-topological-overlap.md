# Soft-thresholded coexpression adjacency and topological overlap

**Setting.** Let a finite family of genes have [expression profiles](../../../../GraphTheory/social-networks/weighted-topological-overlap/profile.md) $x_i$ over the same $n + 2$ samples for a nonnegative integer $n$, with real measured values and no constant profile, let $\mathrm{cor}$ denote the [Pearson correlation](../../../../GraphTheory/social-networks/weighted-topological-overlap/pearson.md) of the sample vectors (the inner product of their mean-centred vectors divided by the product of their Euclidean norms), and let $\beta \ge 1$ be real.

- The [**unsigned soft-thresholded adjacency**](../../../../GraphTheory/social-networks/weighted-topological-overlap/adjacency.md) with power $\beta$ is

    $$a_{ij} = |\mathrm{cor}(x_i, x_j)|^{\beta} \quad (i \neq j), \qquad a_{ii} = 0 .$$

- The [**connectivity**](../../../../GraphTheory/social-networks/weighted-topological-overlap/connectivity.md) of gene $i$ is $k_i = \sum_{u} a_{iu}$.
- The [**topological overlap**](../../../../GraphTheory/social-networks/weighted-topological-overlap/overlap.md) of genes $i \neq j$ is

    $$\omega_{ij} = \frac{l_{ij} + a_{ij}}{\min(k_i, k_j) + 1 - a_{ij}}, \qquad l_{ij} = \sum_{u \neq i, j} a_{iu}a_{uj}.$$

**Proposition.** For every pair of genes $i \neq j$, $0 \le \omega_{ij} \le 1$; and $\omega_{ij} = 0$ if and only if $a_{ij} = 0$ and no gene $u$ has both $a_{iu} > 0$ and $a_{uj} > 0$.

## Sources

- K. L. Childs, R. M. Davidson, C. R. Buell, "Gene coexpression network analysis as a source of functional annotation for rice genes", PLoS One (2011), Methods (WGCNA procedure: unsigned correlation, soft-thresholding power, topological overlap), <https://doi.org/10.1371/journal.pone.0022196>, PMCID PMC3142134.
- B. Zhang, S. Horvath, "A general framework for weighted gene co-expression network analysis", Statistical Applications in Genetics and Molecular Biology (2005), equations (3)–(4), <https://doi.org/10.2202/1544-6115.1128>. The source gives the adjacency and the topological overlap; the bounds and the criterion for $\omega_{ij} = 0$ are derived here.
