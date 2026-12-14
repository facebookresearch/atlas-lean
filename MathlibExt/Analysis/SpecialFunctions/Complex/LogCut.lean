/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Discontinuity of the principal logarithm on the cut

For each real `x < 0`, the principal logarithm `Complex.log` is discontinuous at `x`: with
`ε = π`, every neighbourhood of `x` contains a nonzero `z` with `‖log z - log x‖ ≥ π`.

The points `z = x - t i` with `t > 0` have negative imaginary part, so `arg z < 0`, while
`arg x = π`. The imaginary part of `log z - log x` is `arg z - π < -π`, hence
`‖log z - log x‖ > π`.

## Main results

* `Complex.exists_pi_le_norm_log_sub_log_of_neg`

## References

* M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*,
  edition 1.6 (August 2025), §3.5, paragraph on the negative real axis following Example 3.5.3,
  p. 51, https://matthbeck.github.io/papers/complex.pdf.
-/

@[expose] public section

namespace Complex

open Real

/-- **Discontinuity of the principal logarithm on the cut.** For each real `x < 0` there is
`ε > 0` (namely `ε = π`) such that, for every `δ > 0`, some nonzero complex number `z` satisfies
`‖z - x‖ < δ` and `‖log z - log x‖ ≥ ε`, where `log` is the principal logarithm.

Source: M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*,
edition 1.6 (August 2025), §3.5, paragraph on the negative real axis following Example 3.5.3,
p. 51; the proof is derived here. -/
theorem exists_pi_le_norm_log_sub_log_of_neg {x : ℝ} (hx : x < 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ z : ℂ, z ≠ 0 ∧ ‖z - x‖ < δ ∧ ε ≤ ‖log z - log x‖ := by
  refine ⟨π, Real.pi_pos, fun δ hδ => ⟨x - ((δ / 2 : ℝ) : ℂ) * I, ?_, ?_, ?_⟩⟩
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  · have : ‖(x : ℂ) - ((δ / 2 : ℝ) : ℂ) * I - x‖ = δ / 2 := by
      simp [hδ.le]
    rw [this]
    linarith
  · have him : ((x : ℂ) - ((δ / 2 : ℝ) : ℂ) * I).im < 0 := by
      simp
      linarith
    have harg : arg ((x : ℂ) - ((δ / 2 : ℝ) : ℂ) * I) < 0 := arg_neg_iff.mpr him
    have h1 : (log ((x : ℂ) - ((δ / 2 : ℝ) : ℂ) * I) - log x).im =
        arg ((x : ℂ) - ((δ / 2 : ℝ) : ℂ) * I) - π := by
      simp [log_im, arg_ofReal_of_neg hx]
    calc π ≤ |(log ((x : ℂ) - ((δ / 2 : ℝ) : ℂ) * I) - log x).im| := by
          rw [h1, abs_of_neg (by linarith [Real.pi_pos])]
          linarith
      _ ≤ ‖log ((x : ℂ) - ((δ / 2 : ℝ) : ℂ) * I) - log x‖ := abs_im_le_norm _

end Complex
