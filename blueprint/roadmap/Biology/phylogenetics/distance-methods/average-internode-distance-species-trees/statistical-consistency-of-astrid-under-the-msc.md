# Statistical consistency of ASTRID under the MSC

This page asks whether ASTRID recovers the unrooted species-tree topology as the number of gene trees grows. ASTRID builds a species tree by a balanced minimum evolution local search on average internode distances. The gene trees here are complete and are drawn independently under the multispecies coalescent.

**Setting.** Let $\mathcal G$ be a collection of $k$ unrooted gene trees, each on a subset of $n$ species, and let $S$ be a species tree on the $n$ species. For a gene tree $G$ and taxa $u,v$ of $G$, let $P_G(u,v)$ be the path between their leaves and $d_G(u,v)=|P_G(u,v)|$ its number of edges. Let $\mathcal G_{u,v}$ be the gene trees containing both $u$ and $v$. The *average intertaxon (internode) distance matrix* is

$$\bar d(u,v)=\frac{1}{|\mathcal G_{u,v}|}\sum_{G\in\mathcal G_{u,v}}d_G(u,v).$$

The ASTRID method returns the tree found by a balanced minimum evolution (BME) local search on $\bar d$. This is the default heuristic: it uses a greedy start, then NNI (nearest-neighbor interchange) or SPR (subtree prune and regraft) moves to a local optimum.

The multispecies coalescent (MSC) on $S$ is the model in which each gene tree arises from lineages that coalesce within the branches of $S$. A method is *statistically consistent* for the unrooted species-tree topology if the probability that it returns the unrooted topology of $S$ tends to $1$ as $k\to\infty$.

**Theorem (statistical consistency).** Let the gene trees be on all $n$ species and generated independently under the multispecies coalescent (MSC) on $S$. Then ASTRID run to a local optimum is statistically consistent for the unrooted species-tree topology.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Additive limit of average intertaxon distances](additive-limit-of-average-intertaxon-distances.md)

## Expansion

A matrix $D$ on the taxa is *additive* on a tree $T$ if the edges of $T$ have nonnegative lengths such that, for all taxa $u\ne v$, $D(u,v)$ is the sum of the lengths on the path between $u$ and $v$ in $T$. As $k\to\infty$, $\bar d$ converges almost surely to a matrix that is additive on the unrooted topology of $S$. The BME local search has a positive safety radius. So there is $\epsilon>0$ such that any input $d$ with $\|d-D\|_\infty<\epsilon$ for an additive $D$ on $T$ returns the unrooted topology of $T$. Here $\|d-D\|_\infty=\max_{u,v}|d(u,v)-D(u,v)|$. Consistency then follows from the safety radius, because eventually $\bar d$ is within $\epsilon$ of the limiting additive matrix.

## Sources

- Liu B, Warnow T, "Weighted ASTRID: fast and accurate species trees from weighted internode distances", Algorithms Mol Biol 2023 Jul 19;18:6, Theorem 1, <https://doi.org/10.1186/s13015-023-00230-6>, PMCID PMC10355063.
