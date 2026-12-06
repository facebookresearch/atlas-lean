# The S-construction is simplicial in full Waldhausen categories

For a small full Waldhausen category with a chosen zero object, the chosen-zero $S_n$ categories, with relative cofibrations and objectwise weak equivalences, refine the ordinary simplicial category of interval stages to a simplicial full Waldhausen category. The same is true of the zero-object diagonal variant. In addition, an exact functor $F:\mathcal C\to\mathcal D$ taking the chosen zero of $\mathcal C$ to the chosen zero of $\mathcal D$ induces, by postcomposition, a map of these simplicial full Waldhausen categories, exact in every degree. Identity and composition of such functors are preserved.

## Proof sketch

The full-stage structure and exact reindexing results give the objects and arrows of the refinement. Interval indexing functors compose according to the simplex operators, so precomposition gives the simplicial laws on both objects and morphisms. For postcomposition by $F$, strict preservation of the chosen zero and preservation of cofiber pushouts give stage membership. Applying $F$ to each relative pushout comparison proves preservation of relative cofibrations; weak equivalences and pointwise cofibration pushouts are preserved by exactness. Precomposition and postcomposition commute. The ordinary functor laws therefore hold for these exact simplicial maps.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The full Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)
- [Simplicial Waldhausen categories and exact functors](simplicial-waldhausen-categories.md)

## Proof depends on

- [S-stages carry the full Waldhausen structure](s-stage-full-waldhausen-structure.md)
- [Simplex reindexing is Waldhausen exact](simplex-reindexing-exact.md)
- [Relative S-stage cofibrations admit stage pushouts](relative-stage-pushout.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Functorial S-construction and simplicial operators, §1.3, pp. 328–329](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definition 8.1 and Definition 8.3.1; Exercise IV.8.2](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
