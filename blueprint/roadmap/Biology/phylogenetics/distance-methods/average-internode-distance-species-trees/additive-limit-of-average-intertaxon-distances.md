# Additive limit of average intertaxon distances

This page describes the limit of the average intertaxon distance matrix as the number of gene trees grows. The gene trees here are complete and are drawn independently under the multispecies coalescent on a species tree. This limit is the first step in the consistency proofs for NJst and ASTRID.

**Setting.** Let $\mathcal G$ be a collection of $k$ unrooted gene trees, each on a subset of $n$ species, and let $S$ be a species tree on the $n$ species. For a gene tree $G$ and taxa $u,v$ of $G$, let $P_G(u,v)$ be the path between their leaves and $d_G(u,v)=|P_G(u,v)|$ its number of edges. Let $\mathcal G_{u,v}$ be the gene trees containing both $u$ and $v$. The *average intertaxon (internode) distance matrix* is

$$\bar d(u,v)=\frac{1}{|\mathcal G_{u,v}|}\sum_{G\in\mathcal G_{u,v}}d_G(u,v).$$

The multispecies coalescent (MSC) on $S$ is the model in which each gene tree arises from lineages that coalesce within the branches of $S$. A matrix $D$ on the taxa is *additive* on a tree $T$ if the edges of $T$ have nonnegative lengths such that, for all taxa $u\ne v$, $D(u,v)$ is the sum of the lengths on the path between $u$ and $v$ in $T$. The matrix $\bar d$ *converges almost surely* to $D$ if, with probability $1$, $\bar d(u,v)\to D(u,v)$ for every pair $u,v$.

**Lemma.** Let the gene trees be on all $n$ species and generated independently under the multispecies coalescent (MSC) on $S$. As $k\to\infty$, $\bar d$ converges almost surely to a matrix that is additive on the unrooted topology of $S$.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Expansion

Under the MSC the gene trees on all $n$ species are i.i.d., so by the strong law of large numbers $\bar d(u,v)$ converges to $\mathbb E[d_G(u,v)]$. For any pair $u,v$, the expected number of edges between them in a random gene tree decomposes as a sum of contributions from the species-tree branches that separate $u$ and $v$, plus pendant terms. This is an additive matrix on the unrooted species tree. The argument was first given for the node-count version used by NJst. Counting edges instead of nodes shifts every off-diagonal entry by one and preserves additivity.

## Sources

- Liu B, Warnow T, "Weighted ASTRID: fast and accurate species trees from weighted internode distances", Algorithms Mol Biol 2023 Jul 19;18:6, Background, description of ASTRID (convergence of the intertaxon distance matrix to an additive matrix for the species tree, citing Allman, Degnan and Rhodes 2018), <https://doi.org/10.1186/s13015-023-00230-6>, PMCID PMC10355063.
