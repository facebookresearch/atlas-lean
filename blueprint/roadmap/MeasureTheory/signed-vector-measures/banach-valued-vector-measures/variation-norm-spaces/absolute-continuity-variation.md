# Absolute continuity is preserved by total variation

For a Banach-valued \(m\) and positive \(\mu\), \(m\) vanishes on every \(\mu\)-null measurable set if and only if \(|m|\) is absolutely continuous with respect to \(\mu\).

## Proof outline

Every measurable subset of a \(\mu\)-null set is null, so every partition mass vanishes. Conversely the variation bounds each vector mass.

## Depends on

- [Total variation of a Banach-valued measure](../measure-variation/total-variation.md)
- [Absolute continuity of positive measures](../density-support/positive-measure-absolute-continuity.md)

## Proof depends on

- [Variation is the least positive norm control](../measure-variation/variation-minimal-control.md)
- [Variation bounds every vector mass](../measure-variation/variation-mass-bound.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §2.1 notation |m|<<mu and Proposition 2.1; native variation_apply_eq_zero
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Variation/Basic.lean). 
