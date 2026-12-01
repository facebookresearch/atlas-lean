/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.Analysis.SpecialFunctions.LambertWFunction
public import MathlibExt.NumberTheory.GoldenFactorialExponent
public import MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertKurepaPartialIntegralGoldenFactorialExponentBounds
public import MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertKurepaPartialIntegralLambertSequenceBounds
public import MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertTwoParameterBounds
public import MathlibExt.NumberTheory.LambertSequencePartialExpSum
public import MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertLambertSequenceLtGoldenFactorialExponent
public import MathlibExt.NumberTheory.GoldenRatioLogCounts

/-!
# The golden ratio, factorials, and the Lambert `W` function

Wanted statements from Petojević, Gorjanac Ranitović, Rastovac and Mandić on the golden
sequence `α n` (OEIS A214048), the counting sequence `d m` (OEIS A181716), and bounds for
the left factorial `!n = ∑_{k<n} k!` (OEIS A003422) by Kurepa's partial integral.
The statement `kurepaPartialIntegral_goldenFactorialExponent_bounds` is proved, and
`kurepaPartialIntegral` is defined, in
`MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertKurepaPartialIntegralGoldenFactorialExponentBounds`.
The statement `kurepaPartialIntegral_lambertSequence_bounds` is proved in
`MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertKurepaPartialIntegralLambertSequenceBounds`.
The statement `lambertSequence_lt_goldenFactorialExponent` is proved in
`MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertLambertSequenceLtGoldenFactorialExponent`.

The paper's real sequence `a n = -(n - 1) W₋₁(-(1/(n-1)) (4/7)^(1/(n-1)))` uses the
lower real branch `W₋₁` of the Lambert `W` function. That branch is not defined in the
library, so each statement quantifies over `a` with `n - 1 ≤ a` and
`lambertMap (-a / (n - 1)) = -(1/(n-1)) (4/7)^(1/(n-1))`: writing `y = -a / (n - 1)`,
these say `y ≤ -1` and `y * exp y` equals the argument, which characterizes
`y = W₋₁(argument)` uniquely (`existsUnique_lambertMap_lower_preimage` in
`MathlibExt.Analysis.SpecialFunctions.LambertWFunction`). The same encoding is used for the
two-parameter sequence
`A n m` with `4/7` replaced by `4/(7m)`. `exists_lambertSequence` proves that such `a`
(and `A`) exist for `n ≥ 4`, so the statements are not vacuous.
-/

namespace MetaMathlibExt

open Real

@[expose] public section

/-- **Kurepa's partial integral vanishes at zero.** For every natural number $n$, Kurepa's partial
integral $K_n(x) = \int_0^x e^{-t} \sum_{k=0}^{n-1} t^k \, dt$ satisfies $K_n(0) = 0$.

Source: Petojević, Gorjanac Ranitović, Rastovac and Mandić, *The Golden Ratio,
Factorials, and the Lambert W Function*, Journal of Integer Sequences 27 (2024),
Article 24.5.7, Section 1. -/
public theorem kurepaPartialIntegral_zero (n : ℕ) : kurepaPartialIntegral n 0 = 0 := by
  simp [kurepaPartialIntegral]


end

end MetaMathlibExt
