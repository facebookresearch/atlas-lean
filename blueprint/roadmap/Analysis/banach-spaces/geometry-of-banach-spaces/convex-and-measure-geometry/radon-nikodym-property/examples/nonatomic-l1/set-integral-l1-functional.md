# Integration on a measurable set is a bounded L1 functional

For a positive measure \(\mu\) and measurable I, \(h\) → \(\int_{I}\) \(h\) \(d\)μ defines a continuous linear functional on scalar \(L^1(\mu)\), over the real or complex scalars, of norm at most one.

## Proof outline

Almost-everywhere invariance makes the functional well defined on \(L^1\) classes. Linearity of set integration and \(|\int_{I} h|\) ≤ \(\int_{I}\) \(|h|\) ≤ \(\lVert h\rVert_{1}\) give the operator bound.

## Depends on

- [Continuous dual of a topological module](../../../../../../../Topology/topological-modules/dual-space.md)
- [The space $L^p$ of a measure](../../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Norm of an integral](../../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/L1.lean). L1.integralCLM' and integralCLM, lines 524-531, and norm_Integral_le_one/norm_integral_le, lines 592-604; measurable-set restriction is the explicit norm-bounded deduction.
