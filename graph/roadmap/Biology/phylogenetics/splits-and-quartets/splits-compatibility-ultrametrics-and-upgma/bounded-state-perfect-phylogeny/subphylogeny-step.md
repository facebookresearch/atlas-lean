# Building one subphylogeny from smaller entries

Let $S$ be the row set of an $n\times m$ species matrix with maximum alphabet size $r$. Assume there is no type I split. Let $G$ be a cluster. For each c-cluster properly contained in $G$, suppose a table records whether it admits a subphylogeny and stores one with its connection if it does.

The SUBPHYLOGENY step of Agarwala and Fernández-Baca constructs a subphylogeny for $G$ if one exists and reports failure otherwise. Its time bound, given the smaller entries, is $O(2^{2r}(nm^2+m^3))$.

## Expansion

- Separate the assembly criterion using disjoint c-clusters compatible with a common vector (§4.4, Lemma 11) from the two-piece construction and the forced connection coordinates (§4.4, Lemmas 12–13).
- Specify the singleton return, the choice of a first feasible c-cluster and the search on the remaining rows (§4.5, steps S1–S5). Check each hypothesis of Lemma 13 before using it in the second branch.
- Give the correctness proof and the cost of the nested scans separately (§4.5, Lemma 14 and the running-time analysis). Account for the subset and vector compatibility tests on each candidate.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)
- [Clusters and c-clusters of a species matrix](character-clusters.md)
- [Connecting species and types of splits](connecting-species.md)
- [Subphylogeny of a cluster](subphylogeny.md)

## Proof depends on

- [Restricting a perfect phylogeny to subsets of the species](species-restriction.md)
- [A split criterion for perfect phylogeny](subphylogeny-split.md)
- [Counting c-splits](c-split-bound.md)

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.4, opening assumption and Lemmas 10–13, pp. 66–70; §4.5, SUBPHYLOGENY, Lemma 14 and running time, pp. 70–72.
