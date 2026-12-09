# NP-hardness of the triplet supertree problem

This page concerns the computational complexity of the triplet supertree problem. That problem asks for the supertree that shares the most rooted triplets with a profile of rooted input trees, and the page explains why it is attacked by heuristics rather than solved exactly.

For a rooted tree $T$ let $\mathrm{Tr}(T)$ be the set of rooted triplets $ab|c$ it displays. For a profile $P = (T_1, \dots, T_n)$ of rooted input trees and a supertree $T^*$ on all their leaves, the **triplet-similarity score** is

$$S(P, T^*) = \sum_{i=1}^n |\mathrm{Tr}(T_i) \cap \mathrm{Tr}(T^*)|,$$

and the **triplet supertree problem** asks for $T^*$ maximizing it.

**Theorem.** Consider the triplet supertree problem: given a profile $P$, find a supertree $T^*$ maximizing $S(P, T^*)$. The problem is NP-hard.

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Triplet supertree problem](triplet-supertree-problem.md)

## Proof depends on

None.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Triplet supertree heuristics for the tree of life", BMC Bioinformatics 10 (Suppl 1): S8 (2009), Theorem 1 (credited there to ref. 14), <https://doi.org/10.1186/1471-2105-10-s1-s8>, PMCID PMC2648750.
