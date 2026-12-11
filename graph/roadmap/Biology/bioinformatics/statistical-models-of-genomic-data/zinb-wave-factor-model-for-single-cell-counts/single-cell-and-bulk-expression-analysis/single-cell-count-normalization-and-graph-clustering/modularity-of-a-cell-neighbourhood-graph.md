# Modularity of a partition of a nearest-neighbour cell graph

Let $A = (A_{ii'})$ be a real matrix indexed by the cells $1, \dots, n$, with $A_{ii'} \ge 0$ and $A_{ii'} = A_{i'i}$ for all $i, i'$; let $k_i = \sum_{i'} A_{ii'}$ be the degree of $i$ and $2m = \sum_{i, i'} A_{ii'}$, and assume $2m > 0$.

**Definition (modularity with resolution).** For a partition of the cells into clusters, with $c_i$ the cluster of cell $i$, and a resolution parameter $\gamma > 0$,

$$Q_\gamma \;=\; \frac{1}{2m} \sum_{i, i'} \left( A_{ii'} - \gamma \frac{k_i k_{i'}}{2m} \right) \delta(c_i, c_{i'}),$$

where $\delta$ is the Kronecker delta.

## Remarks

The sources' claims beyond the statement above. Luecken and Theis (2019), "Clustering" section: "This graph representation is obtained using a *K*‐Nearest Neighbour approach (KNN graph). Cells are represented as nodes in the graph. Each cell is connected to its *K* most similar cells, which are typically obtained using Euclidean distances on the PC‐reduced expression space."

## Sources

- M. D. Luecken and F. J. Theis, "Current best practices in single-cell RNA-seq analysis: a tutorial", Molecular Systems Biology 15 (2019), e8746, "Clustering" section, <https://doi.org/10.15252/msb.20188746>, PMCID: PMC6582955.
- M. E. J. Newman and M. Girvan, "Finding and evaluating community structure in networks", Physical Review E 69 (2004), 026113.
- J. Reichardt and S. Bornholdt, "Statistical mechanics of community detection", Physical Review E 74 (2006), 016110, Eqs. (2) and (10) (the form with resolution $\gamma$, summed over $i \neq j$) and Eq. (16) (the case $\gamma = 1$), authors' copy <https://arxiv.org/abs/cond-mat/0603718>.
- V. D. Blondel, J.-L. Guillaume, R. Lambiotte and E. Lefebvre, "Fast unfolding of communities in large networks", Journal of Statistical Mechanics (2008), <https://arxiv.org/abs/0803.0476>.
