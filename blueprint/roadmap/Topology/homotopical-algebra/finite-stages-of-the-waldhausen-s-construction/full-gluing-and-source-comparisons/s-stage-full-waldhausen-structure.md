# S-stages carry the full Waldhausen structure

Let $\mathcal C$ be a small category with a chosen zero object, cofibrations and weak equivalences satisfying the full Waldhausen axioms. Equip source $S_n$ stages with relative zero-row cofibrations and objectwise weak equivalences. They satisfy the full Waldhausen axioms. The zero-object diagonal variant satisfies the same axioms with those same relative and objectwise predicates.

## Proof sketch

The constant-zero stage is a zero object. A stage isomorphism satisfies the relative criterion, as does a map from zero, because its relative maps are respectively isomorphisms or the stage filtration arrows. Composition and cofibration cobase change are supplied by the relative-map lemmas. Objectwise weak equivalences contain isomorphisms and are closed under composition. The stage gluing lemma proves full gluing. For zero-object diagonal stages, diagonal normalization and its cofibration compatibility transfer the cofibration assertions; arbitrary diagonal pushouts remain zero objects, and the same pointwise argument proves gluing. Saturation and the extension axiom are not required.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Gluing](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)

## Proof depends on

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)
- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)
- [Strict normalization respects relative cofibrations](normalization-cofibration-compatibility.md)
- [Relative S-stage cofibrations are closed under composition](relative-cofibrations-compose.md)
- [Relative S-stage cofibrations admit stage pushouts](relative-stage-pushout.md)
- [Full gluing is inherited by S-stages](s-stage-gluing.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Proposition 1.1.4, p. 324; §1.2, pp. 326–327; S_n category structure, §1.3, p. 328](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II Definitions 9.1.1 and 9.3; IV Definitions 8.1–8.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
