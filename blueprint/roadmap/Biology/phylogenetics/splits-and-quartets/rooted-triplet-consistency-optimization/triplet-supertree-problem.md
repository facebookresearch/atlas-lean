# Triplet supertree problem

This page sets up the optimisation problem behind triplet supertrees. It measures how well a single supertree on all taxa agrees with a profile of rooted input trees by counting the rooted triplets they share, and it names the supertree that is sought.

For a rooted tree $T$ let $\mathrm{Tr}(T)$ be the set of rooted triplets $ab|c$ it displays: the triplets for which, in the restriction of $T$ to the leaves $a, b, c$, the least common ancestor of $a$ and $b$ lies strictly below the root. A profile $P = (T_1, \dots, T_n)$ is a tuple of rooted input trees. A supertree of $P$ is a rooted tree whose leaf set is the union of the leaf sets of $T_1, \dots, T_n$.

**Definition.** For a profile $P = (T_1, \dots, T_n)$ of rooted input trees and a supertree $T^*$ on all their leaves, the **triplet-similarity score** is

$$S(P, T^*) = \sum_{i=1}^n |\mathrm{Tr}(T_i) \cap \mathrm{Tr}(T^*)|,$$

and the **triplet supertree problem** asks for $T^*$ maximizing it.

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)

## Proof depends on

None.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Triplet supertree heuristics for the tree of life", BMC Bioinformatics 10 (Suppl 1): S8 (2009), Definition 1 and Problem 1, <https://doi.org/10.1186/1471-2105-10-s1-s8>, PMCID PMC2648750.
