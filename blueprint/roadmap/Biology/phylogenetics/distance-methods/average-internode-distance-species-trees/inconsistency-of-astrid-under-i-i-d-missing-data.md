# Inconsistency of ASTRID under i.i.d. missing data

This page asks whether ASTRID still recovers the unrooted species-tree topology as the number of gene trees grows when the gene trees miss species. Here the gene trees are drawn under the multispecies coalescent, and then they lose taxa independently at random.

**Setting.** Let $\mathcal G$ be a collection of $k$ unrooted gene trees, each on a subset of $n$ species, and let $S$ be a species tree on the $n$ species. For a gene tree $G$ and taxa $u,v$ of $G$, let $P_G(u,v)$ be the path between their leaves and $d_G(u,v)=|P_G(u,v)|$ its number of edges. Let $\mathcal G_{u,v}$ be the gene trees containing both $u$ and $v$. The *average intertaxon (internode) distance matrix* is

$$\bar d(u,v)=\frac{1}{|\mathcal G_{u,v}|}\sum_{G\in\mathcal G_{u,v}}d_G(u,v).$$

The ASTRID method returns the tree found by a balanced minimum evolution (BME) local search on $\bar d$. The search uses a greedy start, then NNI (nearest-neighbor interchange) or SPR (subtree prune and regraft) moves to a local optimum.

The multispecies coalescent (MSC) on $S$ is the model in which each gene tree arises from lineages that coalesce within the branches of $S$. In the *i.i.d. model of missing data*, each gene tree is generated under the MSC on $S$. Then, independently for each gene, a random subset of the taxa is deleted from its tree (in the source's experiments, a uniformly random subset of a fixed size). A method is *statistically consistent* for the unrooted species-tree topology if the probability that it returns the unrooted topology of $S$ tends to $1$ as $k\to\infty$.

**Theorem (inconsistency under i.i.d. missing data).** Let the gene trees in $\mathcal G$ be generated under the i.i.d. model of missing data on $S$. Under the i.i.d. model of missing data, in which every pair of species still co-occurs in a positive fraction of gene trees, ASTRID is not statistically consistent.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

None.

## Sources

- Liu B, Warnow T, "Weighted ASTRID: fast and accurate species trees from weighted internode distances", Algorithms Mol Biol 2023 Jul 19;18:6, Discussion (statistical consistency under models of missing data, citing Rhodes, Nute and Warnow 2020), <https://doi.org/10.1186/s13015-023-00230-6>, PMCID PMC10355063.
