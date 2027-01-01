# NJMerge pipelines are consistent under the MSC

This page asks a question about a divide-and-conquer pipeline. The pipeline splits a species set into disjoint subsets, builds a tree on each subset with a base method, and merges these trees with NJMerge. Does it recover the true species tree with high probability as the number of true gene trees grows, under the multispecies coalescent (MSC) model?

**Pipeline.** Given data on a species set $S$: (1) compute a distance matrix $D$ with a method $M_D$; (2) split $S$ into $k$ pairwise disjoint subsets (for instance by decomposing a neighbor-joining tree on $D$ into subsets of bounded size); (3) estimate a tree on each subset with a method $M_T$, giving constraint trees $\mathcal T = \{T_1, \dots, T_k\}$, which are unrooted binary trees on the subsets; (4) run [NJMerge](njmerge-returns-the-true-tree-on-nearly-additive-input.md) on $(\mathcal T, D)$. Neighbor joining (NJ) is the polynomial-time method that estimates a tree from a dissimilarity matrix. NJMerge is a polynomial-time extension of NJ: it takes $(\mathcal T, D)$ and returns a tree on $S$ that agrees with every tree in $\mathcal T$, but it can fail to return a tree.

**Consistency.** Let $(T, \Theta)$ be an MSC model tree with topology $T$ and numerical parameters $\Theta$ (for example the branch lengths). A method for constructing species trees from true gene trees is statistically consistent under the MSC if, for every $\epsilon > 0$, there is a number $m > 0$ such that, given at least $m$ true gene trees, the method returns $T$ with probability at least $1 - \epsilon$. Here, "neighbor joining on distances from $M_D$" is the method that runs NJ on the matrix $D$ that $M_D$ computes.

**Examples used below.** The average gene-tree internode distance (AGID) matrix is computed by averaging, over the input gene trees, the topological distance between each pair of species. A matrix is additive for a tree when it equals the path lengths between the leaves of that tree under some positive edge lengths. ASTRAL finds, within a constrained search space, a species tree that maximizes the total quartet tree similarity to the input gene trees.

**Theorem.** Suppose the pipeline produces $k$ subsets, neighbor joining on distances from $M_D$ is statistically consistent under the MSC (for example the average gene-tree internode distance matrix, which converges to an additive matrix for the species tree), and $M_T$ is statistically consistent under the MSC (for example ASTRAL). Then the pipeline is statistically consistent under the MSC.

## Depends on

- [NJMerge returns the true tree on nearly additive input](njmerge-returns-the-true-tree-on-nearly-additive-input.md)
- [The multispecies coalescent](../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [NJMerge returns the true tree on nearly additive input](njmerge-returns-the-true-tree-on-nearly-additive-input.md)

## Remarks

The source's claims beyond the statement above. In simulations with 100 and 1000 taxa NJMerge failed to return a tree in under 1% of runs and let SVDquartets and concatenated maximum likelihood finish on 1000-taxon, 1000-gene data sets within 64 GB of memory (Molloy–Warnow, Abstract and Introduction; Performance study).

## Sources

- E. K. Molloy and T. Warnow, "Statistically consistent divide-and-conquer pipelines for phylogeny estimation using NJMerge", Algorithms for Molecular Biology 14 (2019) 14, Definition 6, Corollary 7, Abstract, Introduction and Performance study, <https://doi.org/10.1186/s13015-019-0151-x>, PMCID PMC6642500.
