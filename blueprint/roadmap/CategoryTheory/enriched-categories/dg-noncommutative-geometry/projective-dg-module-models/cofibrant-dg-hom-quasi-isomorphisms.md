# Cofibrant DG Hom preserves target quasi-isomorphisms

For a cofibrant right DG module P and an objectwise quasi-isomorphism M→N, the induced map of DG Hom complexes Hom(P,M)→Hom(P,N) is a quasi-isomorphism. Equivalently Hom(P,A) is acyclic for each objectwise acyclic DG module A. The statement is about the actual enriched module Hom complex.

## Proof sketch

For an acyclic module A, cone(id_(A[-1])) is contractible and its quotient to A is a surjective quasi-isomorphism. Cofibrancy lifts maps from P to that cone; the canonical DG-linear contraction makes each such closed map null-homotopic. Apply the argument in every shift to kill all Hom cohomology. DG Hom carries a target mapping cone to the cone of its induced map, proving the quasi-isomorphism assertion.

## Depends on

- [Is Cofibrant Module](../../../not-yet-classified/dgquasi-functor-models/is-cofibrant-module.md)
- [DGDerived Modules](../../../not-yet-classified/dgquasi-functor-models/dgderived-modules.md)

## Proof depends on

- [The projective DG-module model structure](projective-dg-module-model.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190; locators in the [author copy dated 26 February 2006](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §§3.1–3.2, Hom-complex/homotopy formulas and Proposition 3.1(b), pp. 5–6.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y; locators in the [arXiv:math/0408337v7 edition, 19 October 2006](https://arxiv.org/pdf/math/0408337v7), §3, p. 12, enriched derived Hom of the projective C(R)-model category.
