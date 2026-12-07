# UPGMA data requirement under the molecular clock

Under the multispecies coalescent with a molecular clock, the species tree can be estimated by running UPGMA on the mismatch fractions of the concatenated genes. This page asks how many genes, and how many sites per gene, this method needs to return the true species tree with high probability.

**Model.** A rooted binary species tree $S$ on $n$ leaves (species) $L$ has branch lengths $\tau_e > 0$ in coalescent units and per-branch mutation rates $\mu_e > 0$. For leaves $X, Y$, $\tau_{XY}$ is the length of the path joining them in $S$. Let $f = \min_e\tau_e$ (shortest branch) and $\Delta = \max_{A,B}\tau_{AB}$ (diameter). The molecular clock is the case where every branch has the same rate, $\mu_e = \mu > 0$, and population sizes are constant. Each of $m$ independent genes has a gene tree drawn from the multispecies coalescent on $S$ (one lineage per species). A gene-tree edge $\tilde e$ overlapping species edges $e$ for lengths $\sigma_{e\cap\tilde e}$ gets effective length $\delta_{\tilde e} = \sum_e\mu_e\sigma_{e\cap\tilde e}$, and $k$ sites per gene evolve independently along the gene tree under the Jukes–Cantor model, so two leaves at effective distance $\delta$ differ at a site with probability $\tfrac34(1 - e^{-4\delta/3})$. Write $\chi^{ij}_X$ for the state of species $X$ at site $j$ of gene $i$ and, for leaves $X, Y$,

$$\hat p_{XY} = \frac{1}{mk}\sum_{i\le m,\ j\le k}\mathbf 1\{\chi^{ij}_X \ne \chi^{ij}_Y\}.$$

UPGMA is the agglomerative clustering method that takes a dissimilarity on $L$ and returns a rooted tree. Let $\epsilon > 0$, and let $\binom n3$ be the number of triples of leaves.

**Theorem.** If $\mu_e \equiv \mu$ and population sizes are constant, UPGMA applied to $\hat p$ returns $S$ with probability at least $1-\epsilon$ whenever $k \ge 1$ and

$$m \ge \frac{16\,e^{\frac83\mu\Delta}(8\mu+3)^2}{9\mu^2}\log\Big(\frac{8\binom n3}{\epsilon}\Big)\,f^{-2}.$$

## Depends on

- [The multispecies coalescent](../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Closed form of the Jukes–Cantor difference probability](../../../../substitution-models/jukes-cantor-model/p-diff-eq.md)
- [UPGMA is exact on ultrametrics](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/upgma-exact.md)
- [Clock ultrametric gap of concatenated mismatches](clock-ultrametric-gap-of-concatenated-mismatches.md)

## Proof depends on

- [UPGMA is exact on ultrametrics](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/upgma-exact.md)
- [Clock ultrametric gap of concatenated mismatches](clock-ultrametric-gap-of-concatenated-mismatches.md)

## Expansion

Hoeffding's inequality applied to the $mk$ indicator variables, with a union bound over the $\binom n3$ triples, turns the gap into the sample bound.

## Sources

- Gautam Dasarathy, Robert Nowak, Sebastien Roch, "Data requirement for phylogenetic inference from multiple loci: a new distance method", arXiv (2014). Theorem 2. <https://doi.org/10.48550/arXiv.1404.7055>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 12(2) (2015), 422–432, <https://doi.org/10.1109/tcbb.2014.2361685>; the locator refers to the arXiv version.
