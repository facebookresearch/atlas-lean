# A matroid with an infinite circuit–cocircuit intersection

**Setting.** Matroids are as in [matroids given by rank functions](../representability-of-matroids/matroids-given-by-rank-functions.md), on a possibly infinite ground set; a *circuit* is a minimal dependent set and a *cocircuit* a circuit of the dual. The *dual* of a matroid has the same ground set, and its bases are the complements of the bases of the original (the source's Theorem 3.1). A matroid is *wild* when some circuit meets some cocircuit in an infinite set, and *tame* otherwise.

**Theorem.** There is a wild matroid: one with a circuit $C$ and a cocircuit $D$ such that $C \cap D$ is infinite.

In every infinite matroid known before, every circuit met every cocircuit in a finite set, and that finiteness is what Dress's 1986 axiomatisation of matroids with coefficients assumes; so no such axiomatisation covers all infinite matroids in the sense of Bruhn, Diestel, Kriesell, Pendavingh and Wollan.

One of the source's witnesses (Section 4) is the union of a matroid with itself.

## Depends on

- [Matroids given by rank functions](../representability-of-matroids/matroids-given-by-rank-functions.md)
- [Dress–Wenzel matroids with coefficients in a fuzzy ring](dress-wenzel-fuzzy-rings.md)

## Proof depends on

- That the union of two nearly finitary matroids is a matroid (the source's Theorem 4.1, which it takes from Aigner-Horev, Carmesin and Fröhlich, "Infinite matroid union II"), together with the source's Lemmas 4.2, 4.4 and 4.5 about the particular matroid it builds. None has a page here.

## Expansion

The source builds its witness as the union of a matroid with itself, which is a matroid by the union theorem it cites, and then exhibits a circuit and a cocircuit of that union meeting in an infinite set, through its Lemmas 4.2, 4.4 and 4.5. A page for the union theorem and a page for that construction would carry the proof. The source's Section 3 gives a second witness; its Section 5 shows that one of its matroids is a thin sums matroid whose dual is not one.

## Sources

- N. Bowler and J. Carmesin, "Matroids with an infinite circuit–cocircuit intersection", *Journal of Combinatorial Theory, Series B* 107 (2014), 78–91, doi:[10.1016/j.jctb.2014.02.005](https://doi.org/10.1016/j.jctb.2014.02.005); read in [arXiv:1202.3406v2](https://arxiv.org/abs/1202.3406v2), whose numbering is used, the published text not having been checked: the abstract and Section 1 for the statement and its consequence for Dress's axioms, Theorem 1.2, and Section 4, Theorem 4.3 with its proof and the lemmas it uses.
