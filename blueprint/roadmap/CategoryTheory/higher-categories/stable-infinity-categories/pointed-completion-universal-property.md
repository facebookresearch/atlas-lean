# The colimit universal property of pointed completion

For presentable C and pointed presentable D, precomposition with L:C→C_* is an
equivalence Fun^L(C_*,D)≃Fun^L(C,D).

## Proof sketch

For F:C→D the inverse sends1_C→X to cofib(F1_C→FX). It preserves colimits as the
composition of the induced undercategory left adjoint with pushout along F1_C→0. Every
pointed object is the pushout L(1_C)→L(X)←0 along the fold map from L(1_C); this proves
the inverse identities on full functor categories.

## Depends on

- [Pointed objects of a presentable ∞-category](pointed-completion.md)
- [Presentability and free pointing](pointed-completion-presentability.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §1.2.13, Proposition 5.5.3.11 and Corollary 5.5.2.9.
- Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry, Vol. I, AMS, 2017, Chapter I.1: Some higher algebra — [checked edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §5.1.1–2, zero/cofiber constructions.
