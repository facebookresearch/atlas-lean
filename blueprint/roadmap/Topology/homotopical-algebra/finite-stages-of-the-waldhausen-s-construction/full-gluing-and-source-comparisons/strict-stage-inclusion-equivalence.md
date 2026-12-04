# Strict-zero stages and IsZero stages have equivalent categories

For a small category $\mathcal C$ with cofibrations and a chosen zero object, let $S_n^{\mathrm{str}}(\mathcal C)$ be the full category of source stage diagrams with chosen-zero diagonals, and $S_n^z(\mathcal C)$ the full category of stage diagrams whose diagonal values are zero objects. The inclusion

$$S_n^{\mathrm{str}}(\mathcal C)\longrightarrow S_n^z(\mathcal C)$$

is fully faithful and essentially surjective, hence an equivalence of ordinary categories.

## Proof sketch

Both categories are full subcategories of the same ordinary functor category, so the inclusion is fully faithful. Strict diagonal normalization makes every zero-object diagonal stage naturally isomorphic to a strict stage, proving essential surjectivity. The conclusion concerns the ordinary categories. Cofibration preservation, inherited gluing and exact simplicial compatibility are separate results.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Exact equivalence for chosen quotients, Proposition 1.1.4, p. 324; source S-stage convention, §1.3, p. 328](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definition 8.3; IV Example 3.2.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
