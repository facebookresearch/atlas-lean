# Free DG disk cells are trivial cofibrations

A relative J_T-cell map of right DG modules is a split inclusion on underlying graded modules with a complement which is a direct sum of contractible free disk modules. It is an objectwise quasi-isomorphism and has the left lifting property against every I_T-injective map. These properties are preserved by retracts.

## Proof sketch

Each pushout of 0→F_x(D^n) adds that disk by direct sum. Transfinite composition takes the direct sum of all attached disks. The tensor disk contraction is DG-linear, and its direct sum contracts the complement. A lifting problem against an I-injective map is solved on each disk using degreewise surjectivity and the free/evaluation adjunction; the resulting compatible lifts extend through the transfinite colimit. Retracts preserve quasi-isomorphisms and lifting properties.

## Depends on

- [Generating cells of the projective DG-module model](projective-dg-module-cells.md)

## Proof depends on

- [Lifting against DG cells detects projective fibrations](dg-cell-lifting-classification.md)
- [Limits and colimits of DG modules](dg-module-colimits.md)
- [Free DG modules and evaluation](free-dg-module-evaluation.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190; locators in the [author copy dated 26 February 2006](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), Theorem 3.2, p. 6, projective model small-object proof; Toën Definition 3.1, p. 12, cofibrantly generated module structure. The direct free-disk cell/retract argument is given in the proof.
