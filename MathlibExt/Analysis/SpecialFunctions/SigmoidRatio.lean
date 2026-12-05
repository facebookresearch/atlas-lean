/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The logistic function at `x` and at `-x`

`Real.sigmoid_div_sigmoid_neg`: the logistic function `σ(x) = 1 / (1 + e^{-x})` satisfies
`σ(x) / σ(-x) = e^x` for every real `x`. In evolutionary game theory `σ` is the Fermi imitation
function.

## References

* B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in evolutionary
  games*, PLoS Comput. Biol. 9 (2013) e1003381, Results, "Games with two strategies".
-/

@[expose] public section

namespace Real

/-- **The logistic function at `x` over its value at `-x`.** For every real `x`, the logistic
function `σ(x) = 1 / (1 + e^{-x})` satisfies `σ(x) / σ(-x) = e^x`.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Results, "Games with two strategies",
which states `g₁(x) / g₁(-x) = exp(x)` for the Fermi imitation function
`g₁(x) = 1 / (1 + exp(-x))`; the proof here is from `Real.sigmoid_mul_rexp_neg`. -/
theorem sigmoid_div_sigmoid_neg (x : ℝ) : sigmoid x / sigmoid (-x) = exp x := by
  rw [← sigmoid_mul_rexp_neg, exp_neg]
  have := sigmoid_pos x
  field_simp

end Real
