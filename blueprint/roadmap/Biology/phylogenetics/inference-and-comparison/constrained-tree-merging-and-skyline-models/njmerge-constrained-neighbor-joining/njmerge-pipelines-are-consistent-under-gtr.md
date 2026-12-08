# NJMerge pipelines are consistent under GTR

This page asks a question about a divide-and-conquer pipeline. The pipeline splits a sequence set into disjoint subsets, builds a tree on each subset with a base method, and merges these trees with NJMerge. Does it recover the true gene tree with high probability as the sequences grow longer, under the Generalized Time Reversible (GTR) model of sequence evolution?

**Pipeline.** Given data on a sequence set $S$: (1) compute a distance matrix $D$ with a method $M_D$; (2) split $S$ into $k$ pairwise disjoint subsets (for instance by decomposing a neighbor-joining tree on $D$ into subsets of bounded size); (3) estimate a tree on each subset with a method $M_T$, giving constraint trees $\mathcal T = \{T_1, \dots, T_k\}$, which are unrooted binary trees on the subsets; (4) run [NJMerge](njmerge-returns-the-true-tree-on-nearly-additive-input.md) on $(\mathcal T, D)$. Neighbor joining (NJ) is the polynomial-time method that estimates a tree from a dissimilarity matrix. NJMerge is a polynomial-time extension of NJ: it takes $(\mathcal T, D)$ and returns a tree on $S$ that agrees with every tree in $\mathcal T$, but it can fail to return a tree.

**Consistency.** Let $(T, \Theta)$ be a GTR model tree with topology $T$ and numerical parameters $\Theta$ (for example the substitution rate matrix and the branch lengths). A method for constructing gene trees from DNA sequences is statistically consistent under the GTR model if, for every $\epsilon > 0$, there is a sequence length $l > 0$ such that, given sequences of length at least $l$, the method returns $T$ with probability at least $1 - \epsilon$. Here, "neighbor joining on distances from $M_D$" is the method that runs NJ on the matrix $D$ that $M_D$ computes.

**Theorem.** Suppose the pipeline produces $k$ subsets, neighbor joining on distances from $M_D$ is statistically consistent under the GTR model (for example with log-det distances), and $M_T$ is statistically consistent under GTR (for example maximum likelihood). Then the pipeline is statistically consistent under the GTR model.

## Depends on

- [NJMerge returns the true tree on nearly additive input](njmerge-returns-the-true-tree-on-nearly-additive-input.md)

## Proof depends on

- [NJMerge returns the true tree on nearly additive input](njmerge-returns-the-true-tree-on-nearly-additive-input.md)

## Expansion

Fix $\epsilon$ and choose $\epsilon_D, \epsilon_T > 0$ with $\epsilon_D + k\epsilon_T < \epsilon$. Let $T^*$ be the model topology $T$. For long enough sequences, neighbor joining on $D$ returns $T^*$ with probability at least $1 - \epsilon_D$, and each of the $k$ subset trees agrees with $T^*$ with probability at least $1 - \epsilon_T$. These events are dependent (they come from the same data, and the subsets are chosen from $D$), but the union bound gives probability at least $1 - \epsilon_D - k\epsilon_T > 1 - \epsilon$ that all of them hold. On that event NJMerge returns $T^*$, by the form of Theorem 3 its proof establishes: NJMerge reproduces neighbor joining whenever neighbor joining returns $T^*$ and every constraint tree agrees with $T^*$. (The source multiplies the probabilities as if the events were independent.)

## Sources

- E. K. Molloy and T. Warnow, "Statistically consistent divide-and-conquer pipelines for phylogeny estimation using NJMerge", Algorithms for Molecular Biology 14 (2019) 14, Corollary 5, <https://doi.org/10.1186/s13015-019-0151-x>, PMCID PMC6642500.
