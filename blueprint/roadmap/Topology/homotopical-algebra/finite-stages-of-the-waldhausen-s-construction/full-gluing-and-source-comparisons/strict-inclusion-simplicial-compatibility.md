# Strict-stage inclusions commute with restriction

For a small full Waldhausen category $\mathcal C$, the strict-to-zero-object diagonal inclusions form a natural map of simplicial full Waldhausen categories. Each inclusion is exact. Restricting to the objectwise weak-equivalence categories gives a map of simplicial ordinary categories.

## Proof sketch

Inclusion leaves the interval diagram and its maps unchanged, so it commutes with precomposition by every simplex operator. Relative cofibrations and objectwise weak equivalences use the same predicates, so inclusion preserves them. The constant-zero stages agree, and a strict stage pushout, with chosen-zero diagonal representatives, is also its pushout in the zero-object diagonal category by the pointwise universal property. This proves degreewise exactness. The assertion uses the inclusion direction: a chosen normalization inverse need not commute strictly with an operator that collapses an off-diagonal interval.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Gluing](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)

## Proof depends on

- [S-stages carry the full Waldhausen structure](s-stage-full-waldhausen-structure.md)
- [Simplex reindexing is Waldhausen exact](simplex-reindexing-exact.md)
- [Strict-zero stages and IsZero stages have equivalent categories](strict-stage-inclusion-equivalence.md)
- [Strict normalization respects relative cofibrations](normalization-cofibration-compatibility.md)
- [Relative S-stage cofibrations admit stage pushouts](relative-stage-pushout.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Source stage convention and exact simplicial operators, §1.3, pp. 328–329; equivalence for choices, Proposition 1.1.4, p. 324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definitions 8.3–8.3.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
