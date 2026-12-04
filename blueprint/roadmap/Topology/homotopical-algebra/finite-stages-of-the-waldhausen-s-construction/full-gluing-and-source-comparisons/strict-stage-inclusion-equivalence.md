# Strict-zero stages and IsZero stages have equivalent categories

For a small category $\mathcal C$ with cofibrations and a chosen zero object, let $S_n^{\mathrm{str}}(\mathcal C)$ be the full category of source stage diagrams with chosen-zero diagonals, and $S_n^z(\mathcal C)$ the full category of stage diagrams whose diagonal values are zero objects. The inclusion
$$S_n^{\mathrm{str}}(\mathcal C)\longrightarrow S_n^z(\mathcal C)$$
is fully faithful and essentially surjective, hence an equivalence of ordinary categories.

## Proof sketch

Both categories are full subcategories of the same ordinary functor category, so the inclusion is fully faithful. Strict diagonal normalization makes every zero-object diagonal stage naturally isomorphic to a strict stage, proving essential surjectivity. The conclusion concerns the ordinary categories. Cofibration preservation, inherited gluing and exact simplicial compatibility are separate results.

## Depends on

- [Categories with cofibrations and weak equivalences without gluing](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Zero-object diagonal stage conditions](../is-stage.md)

## Proof depends on

- [Strict diagonal normalization](strict-diagonal-normalization.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Algebraic and Geometric Topology, Lecture Notes in Mathematics 1126, Springer (1985),318–419 — [§§1.1–1.3, pp320–329; source scan493493972df2e5943ebf21e6dae9abe5991aff04b7f50f55d05810fc84d3325e](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II9.1/9.3; IV8.2–8.3.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
