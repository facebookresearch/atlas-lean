# Clock ultrametric gap of concatenated mismatches

Under the multispecies coalescent with a molecular clock, genes are concatenated and each pair of species is compared by the fraction of sites where they differ. This page asks how the expected mismatch fractions relate to the species tree $S$, and how far apart they are on each triple of species.

**Model.** A rooted binary species tree $S$ on $n$ leaves (species) $L$ has branch lengths $\tau_e > 0$ in coalescent units and per-branch mutation rates $\mu_e > 0$. For leaves $X, Y$, $\tau_{XY}$ is the length of the path joining them in $S$, and $f = \min_e\tau_e$ (shortest branch). The molecular clock is the case where every branch has the same rate, $\mu_e = \mu > 0$, and population sizes are constant. Each of $m$ independent genes has a gene tree drawn from the multispecies coalescent on $S$ (one lineage per species). A gene-tree edge $\tilde e$ overlapping species edges $e$ for lengths $\sigma_{e\cap\tilde e}$ gets effective length $\delta_{\tilde e} = \sum_e\mu_e\sigma_{e\cap\tilde e}$, and $k$ sites per gene evolve independently along the gene tree under the Jukes–Cantor model, so two leaves at effective distance $\delta$ differ at a site with probability $\tfrac34(1 - e^{-4\delta/3})$. Write $\chi^{ij}_X$ for the state of species $X$ at site $j$ of gene $i$ and, for leaves $X, Y$,

$$\hat p_{XY} = \frac{1}{mk}\sum_{i\le m,\ j\le k}\mathbf 1\{\chi^{ij}_X \ne \chi^{ij}_Y\},$$

the fraction of sites where $X$ and $Y$ differ in the concatenated genes. $\mathbb E$ denotes expectation over the gene trees and the sites. A triple of leaves has topology $((A,B),C)$ in $S$ when, in $S$ restricted to $A, B, C$, the leaves $A$ and $B$ have a common ancestor that is not an ancestor of $C$. A dissimilarity on $L$ is an ultrametric compatible with $S$ when, for every such triple, its values on $(A,C)$ and $(B,C)$ are equal and not smaller than its value on $(A,B)$.

**Theorem.** If $\mu_e \equiv \mu$ and population sizes are constant, $\{\mathbb E[\hat p_{AB}]\}$ is an ultrametric on $L$ compatible with $S$: for every triple with topology $((A,B),C)$ in $S$,

$$\mathbb E[\hat p_{AC}] = \mathbb E[\hat p_{BC}] > \mathbb E[\hat p_{AB}] + \frac{3e^{-\frac43\mu\tau_{AC}}\,\mu}{8\mu+3}\,f.$$

## Depends on

- [The multispecies coalescent](../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Closed form of the Jukes–Cantor difference probability](../../../../substitution-models/jukes-cantor-model/p-diff-eq.md)
- [Ultrametric on taxa](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-ultrametric.md)

## Proof depends on

None.

## Expansion

$\mathbb E[\hat p_{AB}] = \mathbb E[\tfrac34(1 - e^{-4\delta_{AB}/3})]$ averages over the random gene-tree distance $\delta_{AB}$, whose law under the coalescent depends only on the species-tree path from $A$ to their most recent common ancestral population and above. For $((A,B),C)$, pairs $(A,C)$ and $(B,C)$ have the same law, and the $(A,B)$ pair has an extra chance (of order $f$) to coalesce in their common ancestral branch, giving the gap.

## Sources

- Gautam Dasarathy, Robert Nowak, Sebastien Roch, "Data requirement for phylogenetic inference from multiple loci: a new distance method", arXiv (2014). Theorem 1. <https://doi.org/10.48550/arXiv.1404.7055>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 12(2) (2015), 422–432, <https://doi.org/10.1109/tcbb.2014.2361685>; the locator refers to the arXiv version.
