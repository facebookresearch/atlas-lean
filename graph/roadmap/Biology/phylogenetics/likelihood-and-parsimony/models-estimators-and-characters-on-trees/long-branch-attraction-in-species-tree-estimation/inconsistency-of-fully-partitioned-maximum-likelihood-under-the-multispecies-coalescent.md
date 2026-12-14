# Inconsistency of fully partitioned maximum likelihood under the multispecies coalescent

In the MSC+CFN model, gene trees are drawn independently from the multispecies coalescent on a rooted [species tree](../../../../coalescent-theory/multispecies-coalescent/species-tree.md) with topology, branch lengths and branch-specific rates, and each locus evolves $L$ binary sites down its gene tree under the Cavender–Farris–Neyman (CFN) two-state symmetric substitution model. *Fully partitioned maximum likelihood* estimates a single tree topology $T$ from $m$ loci by maximizing

$$
\ell^*(T, \Lambda_1, \dots, \Lambda_m) = \sum_{j=1}^m \sum_{i=1}^L \log \mathcal{L}(T, \Lambda_j, \chi_{ij}) ,
$$

where each locus $j$ has its own branch lengths $\Lambda_j$ and $\chi_{ij}$ is site $i$ of locus $j$.

**Theorem.** For every locus length $L \ge 1$ there is a [well-formed](well-formed.md) [ultrametric](ultrametric.md) species tree on four species, with [admissible](admissible-lengths.md) positive branch lengths and positive [branch-specific coalescence and mutation rates](branch-rates.md), such that, for data generated under MSC+CFN, as the number of loci $m \to \infty$ the probability of the [event](misleading-event.md) that the fully partitioned maximum likelihood quartet is unique and differs from the species tree's quartet tends to $1$. In particular, fully partitioned maximum likelihood on loci with a bounded number of sites is not statistically consistent, and is even positively misleading.

## Sources

- S. Roch, M. Nute and T. Warnow, "Long-Branch Attraction in Species Tree Estimation: Inconsistency of Partitioned Likelihood and Topology-Based Summary Methods", Systematic Biology 68(2) (2019) 281–297, published online 21 September 2018, <https://doi.org/10.1093/sysbio/syy061>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1803.02800v1.
- S. Roch, M. Nute and T. Warnow, "Long-branch attraction in species tree estimation: inconsistency of partitioned likelihood and topology-based summary methods", arXiv:1803.02800v1 (2018), Introduction, Theorem 1 and Claim 1, <https://doi.org/10.48550/arXiv.1803.02800>. The source states the theorem for a species tree with branch lengths and mutation rates; the statement above takes a four-species ultrametric tree, the case the source's proof constructs, with branch times in one scale and per-branch coalescence and mutation rates, a reparametrisation of the source's per-branch lengths and rates.
