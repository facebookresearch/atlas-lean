# Proportional priors on joint species-delimitation and species-tree models

Yang and Rannala's two priors on joint models of species delimitation and species phylogeny weight each representation (a guide tree with a set of resolved nodes) proportionally. One prior uses the number of labelled histories of the resulting species tree, the other uses equal weights. Each induces a probability for the number of delimited species.

Let $s \ge 3$ labelled populations be given, none of which may be split. A *guide tree* is an unordered [rooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md) whose leaves are the $s$ populations; each of its internal nodes is identified with the set of populations below it ([internal clades](internal-clades.md)). A [*representation*](representation.md) is a guide tree together with a set $U$ of its internal nodes that is [closed under taking ancestors](ancestor-closed.md), possibly empty. The nodes in $U$ stay resolved, and every other internal node is [collapsed](collapse.md): each maximal collapsed subtree becomes one leaf labelled by its set of populations. The resulting tree is the [species tree](species-tree.md) of the representation ([merged tree](merged-tree.md)), its leaves are the [delimited species](species-groups.md), and the [number of species](species-count.md) of the representation is $|U| + 1$.

The two priors give each representation a [weight](weight.md):

- **Prior 0** gives a representation weight equal to the number of labelled histories of its species tree, the [rankings](../../../coalescent-theory/ranked-gene-trees-on-dated-species-trees/rankings.md) of its internal nodes by age that are compatible with the tree.
- **Prior 1** gives every representation weight $1$.

For each prior, $P_d$ is the total weight of the representations with $d$ species divided by the [total weight](normalizer.md) of all representations ([species probability](species-probability.md)). Then:

1. For every representation, the delimited species are $|U| + 1$ nonempty, pairwise disjoint sets of populations whose union is all $s$ populations, and each labels exactly one leaf of the species tree.
2. There are finitely many representations. For each prior the total weight is positive and $P_1 + \dots + P_s = 1$. Under Prior 1, $P_1 = P_2 = P_s$.
3. The [vectors](probability-vector.md) $(P_1, \dots, P_s)$ for $s = 3, 4, 5$ are

| $s$ | Prior 0: $(P_1, \dots, P_s)$ | Prior 1: $(P_1, \dots, P_s)$ |
|---|---|---|
| 3 | $(1/3, 1/3, 1/3)$ | $(1/3, 1/3, 1/3)$ |
| 4 | $(5/22, 5/22, 6/22, 6/22)$ | $(5/21, 5/21, 6/21, 5/21)$ |
| 5 | $(7/47, 7/47, 9/47, 12/47, 12/47)$ | $(7/40, 7/40, 9/40, 10/40, 7/40)$ |

## Remarks

[There are $(2s-3)!! = 1 \cdot 3 \cdots (2s-3)$ guide trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md) on $s$ labelled populations. A representation keeps its guide tree even when another guide tree gives the same model.

## Expansion

Every guide tree has exactly one representation with $U = \varnothing$ (one species), exactly one with $U$ equal to the root alone (two species), and exactly one with $U$ equal to all internal nodes ($s$ species). Under Prior 1 each of the three classes therefore receives total weight $(2s-3)!!$, which proves $P_1 = P_2 = P_s$. For $s = 4$ the 12 caterpillar guide trees generate 4 representations each and the 3 balanced trees generate 5 each, so the Prior 1 normalizing constant is $12 \cdot 4 + 3 \cdot 5 = 63$; under Prior 0 the fully resolved balanced tree has 2 labelled histories, giving $Z = 12 \cdot 4 + 3 \cdot 6 = 66$. Both priors put the same mass on the several representations of one biological model (for instance the one-species model appears once per guide tree), and both favour fewer species than a uniform prior over the 7, 41, 346 and 3797 distinct models for $s = 3, 4, 5, 6$, or than a uniform prior over the $5, 15, 52, 203$ delimitations (Bell numbers). Under the multispecies coalescent the posterior then weights each representation by its marginal likelihood, integrated over population sizes $\theta$, divergence times $\tau$ and the gene trees.

## Sources

- Yang Z, Rannala B. Unguided species delimitation using DNA sequence data from multiple loci. *Molecular Biology and Evolution* 31:3125–3135 (2014), section "Priors on Species Delimitation and Species Phylogeny", Table 1, and Discussion. DOI <https://doi.org/10.1093/molbev/msu279>. PMCID PMC4245825.
