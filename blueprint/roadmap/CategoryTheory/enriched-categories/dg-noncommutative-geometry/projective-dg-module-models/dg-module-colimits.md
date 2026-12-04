# Limits and colimits of DG modules

For a small R-linear DG category T and R commutative, the category of right DG modules has small limits and colimits computed on the underlying cochains at each object, with the induced DG action. Filtered colimits are exact and commute with cohomology at each object. Module epimorphisms are exactly maps surjective in every degree at every object.

## Proof sketch

For colimits, the cochain tensor product preserves colimits, so all action maps and DG identities descend objectwise. For limits the universal projections supply the action, and the identities are detected by them. Kernels and cokernels are componentwise and the forgetful evaluation family is faithful. Filtered colimit exactness is that of R-modules in every degree, yielding cohomology commutation.

## Depends on

- [Right Module](../../../not-yet-classified/dgquasi-functor-models/right-module.md)
- [Canonical Evaluation](../../../not-yet-classified/dgquasi-functor-models/canonical-evaluation.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid2006, VolumeII, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §3.1, C(T) and objectwise exactness; §3.5, p8, coproducts induced from modules.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae167(2007), 615–667, DOI10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), §3, pp11–12, enriched module category and its projective model construction.
