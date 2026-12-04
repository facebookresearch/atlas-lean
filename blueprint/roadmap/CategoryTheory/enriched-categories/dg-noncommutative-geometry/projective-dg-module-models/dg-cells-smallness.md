# DG projective cells are finitely presentable

The domains and codomains of I_T and J_T are finitely presentable in the category of right DG modules. In particular they are small for transfinite relative cell constructions, and the two families admit the small object argument in a suitable regular cardinal.

## Proof sketch

A map from a free disk is determined by one coefficient in M(x)^n; a map from a free sphere is a cycle there. Filtered colimits of R-modules commute with these finite kernel tests. The enriched free/evaluation adjunction therefore shows finite presentability of each domain and codomain. Smallness follows for regular transfinite chains, using the objectwise colimit construction. The chosen generating families and the Hom sets are small, coproducts and pushouts exist, and ordinal iterations are supplied by colimits. The preserved Hom-colimit condition gives precisely IsCardinalForSmallObjectArgument at a suitable regular cardinal.

## Depends on

- [Generating cells of the projective DG-module model](projective-dg-module-cells.md)

## Proof depends on

- [Limits and colimits of DG modules](dg-module-colimits.md)
- [Free DG modules and evaluation](free-dg-module-evaluation.md)

## Sources

- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae167(2007), 615–667, DOI10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), §3, Definition3.1 and cofibrantly generated projective module construction, p12.
- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid2006, VolumeII, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), Theorem3.2, p6, cochain small-object proof route.
