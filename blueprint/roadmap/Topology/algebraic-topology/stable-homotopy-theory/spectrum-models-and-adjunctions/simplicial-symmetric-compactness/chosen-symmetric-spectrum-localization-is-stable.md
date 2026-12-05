# The chosen symmetric-spectrum localization is stable

The infinity-category Sp_U obtained by localizing U-small simplicial symmetric spectra at the HSS stable equivalences is stable. The zero, pullback/pushout and loop/suspension diagrams are the derived diagrams of that same model.

## Proof sketch

HSS supplies the pointed, complete simplicial stable model. Apply the
model localization finite-limit and finite-colimit comparisons to
its fibrant and cofibrant objects. In particular the strict zero
represents zero, since both directions of its derived mapping
spaces are contractible. The circle mapping calculation identifies
the intrinsic loop functor with the derived cotensor and the actual
circle counit and unit are invertible. The independent pointed
finite-limit loop-inversion criterion gives stability. Via diagram
localization the finite spans and cospans can be represented by
strict diagrams; their derived colimits and limits give the same
pushouts and pullbacks (use the direct and inverse diagram models,
respectively). An ordinary triangulated homotopy category alone
would not give this infinity-categorical conclusion.

## Depends on

- [The category of spectra](../../spectra.md)
- [Complete and cocomplete category context](../../../../homotopical-algebra/model-category-development/model-and-enriched-tensor-foundations/complete-and-cocomplete-category-context.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Proof depends on

- [Loop inversion implies stability](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/loop-inversion-stability-criterion.md)
- [The circle models intrinsic suspension and loops](circle-models-intrinsic-suspension-and-loops.md)
- [Circle unit and counit in the chosen stable localization](chosen-spectrum-circle-unit-and-counit-equivalences.md)
- [Full diagram localization of a complete model category](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/model-category-full-diagram-localization.md)
- [Derived direct colimits compute infinity-colimits](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/direct-derived-colimit-is-infinity-colimit.md)

## Expansion

Construct the finite universal diagrams and apply the loop-inversion criterion.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Theorem 3.4.4, Theorem 3.1.14 and the free circle inverse of Example 3.1.10.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Proposition 7.7.4 and its dual for limits and colimits, Theorems 7.7.9 and 7.9.8 and Remark 7.9.10.
- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge, 2022 — [published source](https://emilyriehl.github.io/files/elements.pdf), Theorem 4.4.12(v), pointed finite-limit loop inversion.
