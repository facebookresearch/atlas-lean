# Bounded-state perfect phylogeny

Let $n$ count species, $m$ count characters and $r$ be the largest number of states of a character. Why can fixing $r$ help when both $n$ and $m$ can grow? Agarwala and Fernández-Baca build trees for selected subsets of the observed rows, recording a vertex where each tree can connect to the rest. The [bound on the number of c-splits](c-split-bound.md) controls how many subsets the algorithm has to consider (§§4.3 and 4.6 of the dissertation below).

## Two tree conventions

- [Perfect phylogeny by disjoint state subtrees](leaf-perfect-phylogeny.md)
- [Species matrices for the bounded-state algorithm](species-matrix.md)
- [Perfect phylogeny on state vectors](vector-perfect-phylogeny.md)

In the first convention every taxon labels a leaf. In the algorithm's convention an input vector can itself be an internal vertex. The running-time statement below uses the latter convention. For binary characters on a binary tree, see [the four-gamete test for existence](../exists-perfect-phylogeny-iff.md).

## Splits and the dynamic program

- [Restricting a perfect phylogeny to subsets of the species](species-restriction.md)
- [Clusters and c-clusters of a species matrix](character-clusters.md)
- [Counting c-splits](c-split-bound.md)
- [Connecting species and types of splits](connecting-species.md)
- [Reduction at a type I c-split](type-i-reduction.md)
- [When every observed species must be a leaf](type-ii-leaves.md)
- [Subphylogeny of a cluster](subphylogeny.md)
- [A split criterion for perfect phylogeny](subphylogeny-split.md)
- [Building one subphylogeny from smaller entries](subphylogeny-step.md)
- [Polynomial-time construction for bounded character states](bounded-state-construction.md)

## Related problems

For unbounded state counts, the [NP-completeness statement](../../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/sequencing-threading-and-phylogeny/perfect-phylogeny-np-complete.md) includes NP-hardness. Its [tree predicate](../../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/sequencing-threading-and-phylogeny/is-perfect-phylogeny.md) places species at vertices by a map; it does not require a bijection with the leaves.

Keep the following questions separate from the construction theorem:

- Suppose the data are functions $c_j:X\to\{0,\ldots,r_j-1\}$ for $1\le j\le m$ on $n$ labelled objects, with $r=\max_j r_j$. How can one decide existence and construct a leaf-labelled solution in $O(2^{3r}(nm^3+m^4))$ time, even with repeated rows or unused states? A source for the transfer to this formulation is needed.
- For a state bound growing as $O(\log(m+n))$, the polynomial-time implication still needs a source or a proof.
- Gysel, Lam and Gusfield (2012, paragraph before Definition 2.1, reference 9) report the faster $O(2^{2r}nm^2)$ bound for fixed $r$. A separate treatment should check the algorithm and its proof against the original work.
- For enumeration, a source is still needed for the precise implicit representation of all solutions, including which trees count as distinct.

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §§4.2–4.6, pp. 61–75.
- B. Shutters, S. Vakati and D. Fernández-Baca, [*Incompatible quartets, triplets, and characters*](https://europepmc.org/articles/PMC3694002), Algorithms for Molecular Biology 8 (2013), article 11, Preliminaries, “Unrooted phylogenetic trees” and “Multi-state characters”.
- R. Gysel, F. Lam and D. Gusfield, [*Constructing perfect phylogenies and proper triangulations for three-state characters*](https://europepmc.org/articles/PMC3558378), Algorithms for Molecular Biology 7 (2012), article 26, “Notation and prior results”, paragraph immediately before Definition 2.1 (references 8 and 9).

## Further reading

- R. Agarwala and D. Fernández-Baca, *A polynomial-time algorithm for the perfect phylogeny problem when the number of character states is fixed*, SIAM Journal on Computing 23 (1994), 1216–1224 (not read; unverified).
- S. Kannan and T. Warnow, *A fast algorithm for the computation and enumeration of perfect phylogenies*, SIAM Journal on Computing 26 (1997), 1749–1763 (not read; unverified).
- H. L. Bodlaender, M. R. Fellows and T. J. Warnow, *Two strikes against perfect phylogeny*, ICALP 1992, Lecture Notes in Computer Science 623, 273–283 (not read; unverified).
- M. Steel, *The complexity of reconstructing trees from qualitative characters and subtrees*, Journal of Classification 9 (1992), 91–116 (not read; unverified).
