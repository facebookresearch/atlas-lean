# Statistical consistency of the CTC estimator

This page concerns the maximum triplet consistency (CTC) problem, which picks a rooted species tree that agrees with as many gene-tree triplets as possible. It asks whether the exact and constrained solutions recover the true species tree when the gene trees evolve under the multispecies coalescent.

**Setting.** Given rooted binary gene trees $\mathcal G = \{g_1, \dots, g_k\}$ on taxon set $X$ with $|X| = n$, let $w_{\mathcal G}(t)$ be the number of gene trees agreeing with rooted triplet $t$. For a rooted binary tree $T$ on $X$ and a three-taxon subset $r \subseteq X$, $T|_r$ is the rooted triplet obtained by restricting $T$ to the three taxa in $r$. Each internal node of a rooted binary tree defines a subtree-bipartition, the pair of taxon sets below its two children. The **maximum triplet consistency (CTC)** problem seeks a rooted binary species tree $T$ maximizing $\sum_{r} w_{\mathcal G}(T|_r)$ over all three-taxon subsets $r$, i.e. the total number of (gene tree, triplet) agreements. The exact solution searches all rooted binary species trees on $X$. In the constrained version, only species trees whose every subtree-bipartition occurs in some gene tree are searched. A sequence of estimates converges in probability to the true species tree topology when the probability that it equals that topology tends to one.

**Theorem.** If the gene trees are true gene trees evolving independently within a species tree under the multispecies coalescent, then both the exact and the constrained CTC solutions converge in probability to the true species tree topology as $k \to \infty$.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)

## Proof depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Expansion

A rooted three-taxon species tree has no anomaly zone: under the multispecies coalescent, the gene-tree triplet matching the species tree has probability $1 - \tfrac23 e^{-\tau}$, larger than each alternative's $\tfrac13 e^{-\tau}$ for internal branch length $\tau > 0$ in coalescent units. So for every triplet the species-tree resolution wins the majority with probability tending to one, the true tree maximizes every summand at once, and any other tree loses on at least one triplet. The construction mirrors quartet-based estimators but uses rooted triplets, whose majority is consistent for rooted gene trees.

## Sources

- M. Islam, K. Sarker, T. Das, R. Reaz, M. S. Bayzid, "STELAR: a statistically consistent coalescent-based species tree estimation method by maximizing triplet consistency", BMC Genomics 21:136 (2020), Theorem 1, <https://doi.org/10.1186/s12864-020-6519-y>, PMCID PMC7011378.
