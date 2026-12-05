# Iterated S-stages inherit full gluing

Let $\mathcal C$ be a small full Waldhausen category with a chosen zero object. For every finite list of stage degrees $(n_1,\ldots,n_r)$, the iterated category

$$S_{n_r}\bigl(\cdots S_{n_1}(\mathcal C)\cdots\bigr)$$

has the full Waldhausen structure. The construction is exact in every simplex direction and is functorial in exact functors of the base category that preserve the chosen zero strictly. In each simplicial direction one can use either diagonal convention, with the corresponding relative cofibrations and objectwise weak equivalences.

## Proof sketch

Induct on the number of stages. The full-stage theorem makes the preceding iterate a full Waldhausen category, so the next stage construction applies. Its zero object is the constant-zero diagram. The exact functorial refinement sends each exact inner restriction to an exact functor on the outer stage category; the outer restriction is exact by the reindexing theorem. These give all simplex directions and commute because precomposition in distinct indexing variables commutes.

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
- [The S-construction is simplicial in full Waldhausen categories](simplicial-full-waldhausen-refinement.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Iterated S-constructions and exact functoriality, §1.3, pp. 328–330](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [Exercise II.9.4 and IV Definitions 8.3–8.3.1, full structure and exact operators; IV Remark 8.5.5, iteration](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
