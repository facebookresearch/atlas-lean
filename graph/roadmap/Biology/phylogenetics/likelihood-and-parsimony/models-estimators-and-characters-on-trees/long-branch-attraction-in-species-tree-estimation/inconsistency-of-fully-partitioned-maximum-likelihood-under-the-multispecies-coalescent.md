# Inconsistency of fully partitioned maximum likelihood under the multispecies coalescent

In the MSC+CFN model, gene trees are drawn independently from the multispecies coalescent on a rooted species tree with topology, branch lengths (in coalescent units) and branch-specific mutation rates, and each locus evolves $L$ binary sites down its gene tree under the Cavender–Farris–Neyman (CFN) two-state symmetric substitution model. *Fully partitioned maximum likelihood* estimates a single tree topology $T$ from $m$ loci by maximizing

$$
\ell^*(T, \Lambda_1, \dots, \Lambda_m) = \sum_{j=1}^m \sum_{i=1}^L \log \mathcal{L}(T, \Lambda_j, \chi_{ij}) ,
$$

where each locus $j$ has its own branch lengths $\Lambda_j$ and $\chi_{ij}$ is site $i$ of locus $j$.

**Theorem.** Fully partitioned maximum likelihood on loci with a bounded number of sites is not statistically consistent and is even positively misleading: for every locus length $L \ge 1$ there is a species tree (topology, branch lengths and mutation rates) such that, for data generated under MSC+CFN, as the number of loci $m \to \infty$ the maximum likelihood topology is unique and differs from the true species tree topology with probability tending to $1$.

## Remarks

**The source's version.** By Roch, Nute and Warnow's Theorem 1 (in "Multi-locus evolution under the MSC"), fully partitioned maximum likelihood, under the MSC+CFN model and on loci with boundedly many sites, fails to be statistically consistent, and is, worse, positively misleading: for every length $L\in\mathbb{N}$ some species tree, with its mutation rates, branch lengths and topology, is such that, for data that the MSC+CFN model generates, in the limit $m\rightarrow\infty$ of many loci the probability that a unique maximum likelihood topology exists and differs from the true species tree topology tends to 1. The statement reads their $L\in\mathbb{N}$ as $L \ge 1$: their Introduction caps how many sites each locus has at some $L\in\mathbf{Z}_{+}$, and the claim from which they prove the theorem (they derive their main theorems, one for one, from the basic claims that follow) is stated for every length $L\geq 1$ (Claim 1, in "Theoretical framework").

## Sources

- S. Roch, M. Nute and T. Warnow, "Long-Branch Attraction in Species Tree Estimation: Inconsistency of Partitioned Likelihood and Topology-Based Summary Methods", Systematic Biology 68(2) (2019) 281–297, published online 21 September 2018, <https://doi.org/10.1093/sysbio/syy061>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1803.02800v1.
- S. Roch, M. Nute and T. Warnow, "Long-branch attraction in species tree estimation: inconsistency of partitioned likelihood and topology-based summary methods", arXiv:1803.02800v1 (2018), Introduction, Theorem 1 and Claim 1, <https://doi.org/10.48550/arXiv.1803.02800>.
