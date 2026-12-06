# Inconsistency of fully partitioned maximum likelihood under the multispecies coalescent

In the MSC+CFN model, gene trees are drawn independently from the multispecies coalescent on a rooted species tree with topology, branch lengths (in coalescent units) and branch-specific mutation rates, and each locus evolves $L$ binary sites down its gene tree under the Cavender–Farris–Neyman (CFN) two-state symmetric substitution model. *Fully partitioned maximum likelihood* estimates a single tree topology $T$ from $m$ loci by maximizing

$$
\ell^*(T, \Lambda_1, \dots, \Lambda_m) = \sum_{j=1}^m \sum_{i=1}^L \log \mathcal{L}(T, \Lambda_j, \chi_{ij}) ,
$$

where each locus $j$ has its own branch lengths $\Lambda_j$ and $\chi_{ij}$ is site $i$ of locus $j$.

**Theorem.** Fully partitioned maximum likelihood on loci with a bounded number of sites is not statistically consistent and is even positively misleading: for every locus length $L \ge 1$ there is a species tree (topology, branch lengths and mutation rates) such that, for data generated under MSC+CFN, as the number of loci $m \to \infty$ the maximum likelihood topology is unique and differs from the true species tree topology with probability tending to $1$.

## Remarks

**The source's version.** Roch, Nute and Warnow state: "Under the MSC+CFN model, fully partitioned maximum likelihood on loci with a bounded number of sites is not statistically consistent and is even positively misleading. That is, for any length $L\in\mathbb{N}$, there is a species tree with topology, branch lengths and mutation rates such that, given data generated under the MSC+CFN model, as the number of loci $m\rightarrow\infty$, the maximum likelihood topology is unique and is different from the true species tree topology with probability going to 1." (Theorem 1, in "Multi-locus evolution under the MSC"). The statement reads their $L\in\mathbb{N}$ as $L \ge 1$: their Introduction bounds "the number of sites per locus" "by some $L\in\mathbf{Z}_{+}$", and the claim from which they prove the theorem ("Our main theorems are implied respectively by the following basic claims") is stated "For any length $L\geq 1$" (Claim 1, in "Theoretical framework").

## Expansion

The counterexample is a four-taxon Felsenstein-zone configuration: two long pendant branches separated by a short internal branch. With only $L$ sites per locus and free branch lengths per locus, each locus contributes a likelihood that favours grouping the long branches, and this bias does not average out as $m \to \infty$ because the per-locus information stays bounded; the law of large numbers then fixes the wrong topology. Increasing the number of loci cannot compensate for short loci: concatenation-style analyses with locus-specific parameters inherit long-branch attraction.

## Sources

- S. Roch, M. Nute and T. Warnow, "Long-Branch Attraction in Species Tree Estimation: Inconsistency of Partitioned Likelihood and Topology-Based Summary Methods", Systematic Biology 68(2) (2019) 281–297, published online 21 September 2018, <https://doi.org/10.1093/sysbio/syy061>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1803.02800v1.
- S. Roch, M. Nute and T. Warnow, "Long-branch attraction in species tree estimation: inconsistency of partitioned likelihood and topology-based summary methods", arXiv:1803.02800v1 (2018), Introduction, Theorem 1 and Claim 1, <https://doi.org/10.48550/arXiv.1803.02800>.
