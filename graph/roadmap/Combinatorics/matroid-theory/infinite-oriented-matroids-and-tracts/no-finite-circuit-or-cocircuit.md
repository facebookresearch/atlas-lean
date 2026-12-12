# A matroid with no finite circuit and no finite cocircuit

**Setting.** A *matroid* on a ground set $E$ is as in [matroids given by rank functions](../representability-of-matroids/matroids-given-by-rank-functions.md), the ground set being allowed to be infinite. A *circuit* is a minimal dependent set, and a *cocircuit* is a circuit of the dual matroid, the dual having the same ground set and the complements of the original's bases as its bases (the source's Theorem 3.1). In a graph, a *ray* is a one-way infinite path and a *double ray* a two-way infinite path; the *elementary algebraic cycles* of a graph are the edge sets of its finite cycles and of its double rays. Write $T_\infty$ for the tree in which every vertex has countably infinitely many neighbours.

**Theorem.** The elementary algebraic cycles of $T_\infty$ are the circuits of a matroid on its edge set, and that matroid has no finite circuit and no finite cocircuit.

Its circuits are the edge sets of the double rays of $T_\infty$, since the tree has no finite cycle, and each is infinite; no cocircuit is finite either. So an infinite matroid can have circuits and cocircuits none of which is finite. In a finite matroid, every circuit and every cocircuit that exists is finite, although it may have none of one kind.

## Depends on

- [Matroids given by rank functions](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

- The elementary algebraic cycles of a graph with no subdivision of the Bean graph are the circuits of a matroid (the source's Theorem 2.5, which it credits to Higgs). Lemma 3.11 excludes intersection size one for a circuit paired with a dual circuit. Neither result has a page here.

## Expansion

The source's proof has two halves. The circuits are as described by its Theorem 2.5, since $T_\infty$ contains no subdivision of the Bean graph. That every cocircuit is infinite uses Lemma 3.11 together with the observation that every nonempty finite edge set of $T_\infty$ is met by some double ray in exactly one edge. Pages for those two results would carry the proof.

## Sources

- H. Bruhn, R. Diestel, M. Kriesell, R. Pendavingh and P. Wollan, "Axioms for infinite matroids", *Advances in Mathematics* 239 (2013), 18–46, doi:[10.1016/j.aim.2013.01.011](https://doi.org/10.1016/j.aim.2013.01.011); read in [arXiv:1003.3919v3](https://arxiv.org/abs/1003.3919v3), whose numbering is used, the published text not having been checked: Section 2.5, Example 2.7 with its proof, which cites Theorem 2.5 and Lemma 3.11, and Section 2.4 for the elementary algebraic cycles.
