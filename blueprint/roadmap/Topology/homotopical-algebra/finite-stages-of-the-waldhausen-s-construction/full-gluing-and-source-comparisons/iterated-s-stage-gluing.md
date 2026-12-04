# Iterated S-stages inherit full gluing

Let $\mathcal C$ be a small full Waldhausen category. For every finite list of stage degrees $(n_1,\ldots,n_r)$, the iterated category

$$S_{n_r}\bigl(\cdots S_{n_1}(\mathcal C)\cdots\bigr)$$

has the full Waldhausen structure. The construction is exact in every simplex direction and is functorial in zero-preserving exact functors of the base category. This assertion applies to each strict or zero-object diagonal stage convention chosen for the iterates.

## Proof sketch

Induct on the number of stages. The full-stage theorem makes the preceding iterate a full Waldhausen category, so the next stage construction applies. Its zero object is the constant-zero diagram. The exact functorial refinement sends each exact inner restriction to an exact functor on the outer stage category; the outer restriction is exact by the reindexing theorem. These give all simplex directions and commute because precomposition in distinct indexing variables commutes. This proves iterated gluing and exactness without an additivity or delooping argument.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Gluing](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)

## Proof depends on

- [S-stages carry the full Waldhausen structure](s-stage-full-waldhausen-structure.md)
- [Simplex reindexing is Waldhausen exact](simplex-reindexing-exact.md)
- [The S-construction is simplicial in full Waldhausen categories](simplicial-full-waldhausen-refinement.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Iterated S-constructions and exact functoriality, §1.3, pp. 328–330](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definitions 8.3–8.3.1 and 8.5; no use of Lemma 8.5.4 for this assertion](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
