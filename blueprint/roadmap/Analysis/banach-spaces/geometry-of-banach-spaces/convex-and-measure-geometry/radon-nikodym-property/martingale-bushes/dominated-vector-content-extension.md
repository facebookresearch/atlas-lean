# Extend a norm-dominated vector content

Let a set algebra generate \(\Sigma\), \(\mu\) be a finite positive measure, \(C\) ≥ 0 a finite real number, and m0 an additive \(E\)-valued content with \(\lVert m0(A)\rVert\) ≤ \(C\) \(\mu(A)\) on the algebra. For a real or complex Banach \(E\), m0 extends to a norm-countably-additive vector measure \(m\) with \(|m|\) ≤ \(C\) \(\mu\).

## Proof outline

Absorb \(C\) into the finite control measure \(C\) \(\mu\). For a measurable \(S\) choose algebra sets \(B_{n}\) converging to \(S\) in the control-measure symmetric-difference metric. The estimate \(\lVert m0(B_{n})-m0(B_{k})\rVert\)≤\(C\) \(\mu(B_{n} symmetricDifference B_{k})\) makes their masses Cauchy. Completeness gives a limit independent of the approximating sequence. Define this mass on measurable sets and zero otherwise. Finite additivity passes to limits; the control of countable-union tails gives norm countable additivity. Apply variation minimal control to obtain \(|m|\)≤\(C\) \(\mu\). The case \(C\)=0 gives the zero measure directly.

## Depends on

- [Vector-valued countably additive measures](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/vector-measure.md)
- [Total variation of a Banach-valued measure](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/total-variation.md)

## Proof depends on

- [Variation is the least positive norm control](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/variation-minimal-control.md)
- [Finite unions from a generating semiring approximate measurable sets in measure](finite-measure-algebra-approximation.md)
- [Variation bounds every vector mass](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/variation-mass-bound.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Theorem 2.5 associated-measure construction; native AddContent extension
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/AddContent.lean). `MeasureTheory.VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure_of_generateFrom`
