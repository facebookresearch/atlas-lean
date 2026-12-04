# Vector measures and variation

On a measurable space (\(\Omega\),\(\Sigma\)), a vector measure with values in a commutative additive monoid equipped with a topology \(M\) is a set function \(m\) with \(m(\varnothing)\)=0, zero on nonmeasurable sets, such that for each countable pairwise disjoint measurable family (\(A_{n}\)), the net of finite subsums of (\(m(A_{n})\)) converges to \(m(union_{n} A_{n})\). Banach-valued measures use the additive topological group of the Banach space.

## Idea

Countable additivity concerns convergence in the target space. Variation measures the total norm of all partition masses, while real semivariation measures scalar probes and controls the range even when variation is infinite.

## Statements

- [Vector-valued countably additive measures](vector-measure.md)
- [Total variation of a Banach-valued measure](total-variation.md)
- [Variation is the least positive norm control](variation-minimal-control.md)
- [Finite variation of a vector measure](finite-variation.md)
- [Finite variation is equivalent to finite positive control](finite-variation-control-equivalence.md)
- [Variation is subadditive under addition](variation-addition.md)
- [Variation scales by the scalar modulus](variation-scalar-multiplication.md)
- [Real semivariation of a vector measure](real-semivariation.md)
- [Every norm-countably-additive vector measure has finite real semivariation](semivariation-finite.md)
- [Variation bounds every vector mass](variation-mass-bound.md)
- [The finite bound supplied by real semivariation](real-semivariation-bound.md)
- [A vector measure has a bounded range](vector-measure-range-bound.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §2.1 vector measure definition; native Defs structure
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.VectorMeasure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Defs.lean#L49).
