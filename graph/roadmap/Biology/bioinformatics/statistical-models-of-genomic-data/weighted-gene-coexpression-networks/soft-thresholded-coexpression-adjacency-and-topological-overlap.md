# Soft-thresholded coexpression adjacency and topological overlap

**Setting.** Let $G$ be a finite set of genes. For each $i \in G$, let $x_i \in \mathbb R^{m}$ be a nonconstant expression profile on the same $m \ge 2$ samples. Write $\mathrm{cor}$ for the empirical [Pearson correlation](../../../../GraphTheory/social-networks/weighted-topological-overlap/pearson.md).

- The [unsigned soft-thresholded adjacency](../../../../GraphTheory/social-networks/weighted-topological-overlap/adjacency.md) with real power $\beta \ge 1$ is

    $$a_{ij} = |\mathrm{cor}(x_i, x_j)|^{\beta} \in [0,1] \quad (i \neq j), \qquad a_{ii} = 0 .$$

- The [connectivity](../../../../GraphTheory/social-networks/weighted-topological-overlap/connectivity.md) of gene $i$ is $k_i = \sum_{u \in G} a_{iu}$.
- The [topological overlap](../../../../GraphTheory/social-networks/weighted-topological-overlap/overlap.md) is $\omega_{ii} = 1$ and, for $i \neq j$,

    $$\omega_{ij} = \frac{l_{ij} + a_{ij}}{\min(k_i, k_j) + 1 - a_{ij}}, \qquad l_{ij} = \sum_{u \in G \setminus \{i,j\}} a_{iu}a_{uj}.$$

**Proposition.** For every $i \neq j$, $0 \le \omega_{ij} \le 1$; $\omega_{ij} = 0$ if and only if $a_{ij} = 0$ and $i, j$ share no neighbor of positive weight.

Here a shared neighbor is a gene $u \in G$ with $a_{iu} > 0$ and $a_{uj} > 0$. If $G$ has fewer than two genes, there is no pair to check.

## Remarks

The source's claims beyond the statement above.

Childs, Davidson and Buell describe hierarchical clustering of the dissimilarities $1 - \omega_{ij}$ for normalized, log-transformed profiles filtered for variability. They identify modules by a dynamic tree cut and note that the unsigned network can group negatively correlated genes together as well as positively correlated ones (2011, Methods and Discussion) (not read; unverified).

**Effect of the power.** Childs, Davidson and Buell describe how increasing $\beta$ downweights weak nonzero correlations relative to stronger ones without removing them. They discuss choosing the smallest power for which the connectivity distribution approximates a power law (2011, Methods and Discussion) (not read; unverified).

In their rice analysis, Childs et al. report that at higher powers fewer genes have a strong edge and fewer genes are assigned to modules. At lower powers they find more modules and more assigned genes, but less coherent expression within modules. They also describe how analysing experiments separately can reveal tissue- or treatment-specific coexpression obscured by pooling the samples (2011, Discussion) (not read; unverified).

## Sources

- K. L. Childs, R. M. Davidson, C. R. Buell, "Gene coexpression network analysis as a source of functional annotation for rice genes", PLoS One (2011), Methods (WGCNA procedure: unsigned correlation, soft-thresholding power, topological overlap, dynamic tree cut, choice of the power) and Discussion, <https://doi.org/10.1371/journal.pone.0022196>, PMCID PMC3142134.
- B. Zhang, S. Horvath, "A general framework for weighted gene co-expression network analysis", Statistical Applications in Genetics and Molecular Biology (2005), <https://doi.org/10.2202/1544-6115.1128>.
