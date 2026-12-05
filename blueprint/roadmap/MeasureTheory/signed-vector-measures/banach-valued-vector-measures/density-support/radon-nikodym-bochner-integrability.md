# Radon–Nikodym multiplication transfers Bochner integrability

Let \(\nu\) be a \(\sigma\)-finite measure with a Lebesgue decomposition relative to \(\mu\), and assume \(\nu\ll\mu\). For any function \(f\) with values in a real normed space, the function \(x\mapsto r(x) f(x)\) is Bochner integrable with respect to \(\mu\) if and only if \(f\) is integrable with respect to \(\nu\). Here \(r(x)\) is the real value of the canonical Radon–Nikodym derivative \((d\nu/d\mu)(x)\), with \(\infty\) converted to zero.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.integrable_rnDeriv_smul_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean#L580).
