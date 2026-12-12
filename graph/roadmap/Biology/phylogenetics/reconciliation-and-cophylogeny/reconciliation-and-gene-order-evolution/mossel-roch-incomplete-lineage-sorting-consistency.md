# Mossel-Roch consistent species-tree estimation under incomplete lineage sorting

Under the multispecies coalescent, estimating each species divergence by the minimum over loci of the pairwise gene coalescence times is statistically consistent and recovers the species tree from logarithmically many loci.

Let $S$ be a rooted binary species tree on $n$ species with contemporaneous leaves and internal branch lengths at least $f>0$ in coalescent units, and let $k$ loci each sample at least one lineage from every species, with gene trees whose coalescence times, measured backward from the present on the same clock, are drawn independently across loci from the multispecies coalescent on $S$ and observed exactly. For species $A,B$ put $\widehat\tau(A,B)=\min_{\text{loci}}\min\{t:\ \text{a gene from }A\text{ and a gene from }B\text{ coalesce at time }t\}$.

**Theorem (Mossel–Roch, 2010).** Under the hypotheses above, single-linkage clustering of $\widehat\tau$ recovers the rooted topology of $S$ on the event that, for every internal vertex $u$ of $S$ other than the root, some locus has a coalescence between a lineage from one child clade of $u$ and a lineage from the other child clade before the end of the branch above $u$; there is an absolute constant $C$ such that, for every $\eta\in(0,1)$,

$$
k\ \ge\ \frac{C}{f}\big(\log n+\log(1/\eta)\big)\ \implies\ \mathbb P\big(\widehat S=S\big)\ge1-\eta .
$$

Since no two lineages can coalesce before the corresponding species divergence, $\widehat\tau(A,B)\ge\tau(A,B)$ for every pair. On the event above, for each non-root internal vertex $u$ with child clades $C_1,C_2$, the minimum of $\widehat\tau(A,B)$ over $A\in C_1$, $B\in C_2$ is less than the divergence time of the parent of $u$; individual pairs may exceed it, but single linkage merges clusters by these minima, so it reconstructs the clades of $S$ bottom-up. For one locus, a fixed pair of lineages from the two child clades of $u$ coalesces within the branch above $u$ (of length at least $f$) except with probability at most $e^{-f}$, so the event fails at $u$ with probability at most $e^{-kf}$, and a union bound over fewer than $n$ internal vertices gives the display. Equality $\widehat S=S$ is equality of rooted topologies.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Single linkage gives the maximal subdominant ultrametric](../../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/le-sl-dist.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multispecies coalescent with exactly observed coalescence times on a common clock.
2. Minimum-coalescence-time estimator, single linkage, and the per-edge failure bound e^{-kf}.
3. Union bound giving O(f^{-1}(log n + log(1/eta))) loci.

## Sources

- [E. Mossel and S. Roch, *Incomplete Lineage Sorting: Consistent Phylogeny Estimation from Multiple Loci*, IEEE/ACM Transactions on Computational Biology and Bioinformatics (2010)](https://doi.org/10.1109/tcbb.2008.66)
