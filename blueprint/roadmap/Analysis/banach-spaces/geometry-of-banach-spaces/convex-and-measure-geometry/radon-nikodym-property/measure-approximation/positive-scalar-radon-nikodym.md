# Scalar densities between finite positive measures

If \(\mu\),\(\nu\) are finite positive measures and \(\nu\)<<\(\mu\), there is a measurable nonnegative scalar \(h\), finite almost everywhere and integrable, such that \(\nu\)=\(h\) \(\mu\).

## Proof outline

Use \(r\)=\(d\)ν/\(d\)μ, whose positive weighted measure is \(\nu\). Since \(\nu\) is finite, \(r\) is finite \(\mu\)-almost everywhere and its real conversion \(h\) is integrable. The function \(h\) is measurable and nonnegative everywhere. Almost-everywhere equality of \(r\) with ofReal(\(h\)) preserves weighted measures, giving \(\nu\)=\(h\) \(\mu\).

## Depends on

- [Absolute continuity of positive measures](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/density-support/positive-measure-absolute-continuity.md)
- [σ-algebra](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [The positive Radon–Nikodym derivative recovers a measure](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/density-support/positive-radon-nikodym-equality.md)
- [The real Radon–Nikodym derivative is integrable on finite-mass sets](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/density-support/real-radon-nikodym-integrability.md)
- [A sigma-finite measure has an almost everywhere finite Radon–Nikodym derivative](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/density-support/radon-nikodym-derivative-finite.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Classical scalar RN used in Theorem 2.3; fixed positive-measure RN implementation
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean). `MeasureTheory.Measure.withDensity_rnDeriv_eq`, `MeasureTheory.Measure.integrableOn_toReal_rnDeriv`
