/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Complex.Basic

/-!
# The maximum norm controls the integral norm

For `a < b` and a function `f : ℝ → ℂ` continuous on `[a, b]`, the integral norm
`‖f‖₂ = (∫_a^b |f t|² dt)^{1/2}` and the maximum norm `‖f‖_∞ = max_{a ≤ t ≤ b} |f t|` satisfy
`‖f‖₂ ≤ √(b - a) ‖f‖_∞`. The maximum is written as the supremum of `|f|` over `[a, b]`, which the
continuous modulus attains on the compact interval. The proof bounds `|f t|²` by `‖f‖_∞²` and
integrates the constant.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators*, 2nd ed., AMS Graduate Studies in Mathematics 157, §0.3, (0.51).
-/

namespace MetaMathlibExt

open Set

@[expose] public section

/-- **The maximum norm controls the integral norm.** For real numbers `a < b` and a function
`f : ℝ → ℂ` continuous on `[a, b]`,
`√(∫_a^b ‖f t‖² dt) ≤ √(b - a) · sup_{t ∈ [a, b]} ‖f t‖`: the integral norm of `f` on `[a, b]` is
at most `√(b - a)` times its maximum norm.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators*, 2nd ed., AMS Graduate Studies in Mathematics 157, §0.3, (0.51). -/
public theorem sqrt_integral_norm_sq_le_sqrt_mul_sSup {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) :
    Real.sqrt (∫ t in a..b, ‖f t‖ ^ 2) ≤
      Real.sqrt (b - a) * sSup ((fun t => ‖f t‖) '' Icc a b) := by
  set M := sSup ((fun t => ‖f t‖) '' Icc a b)
  have hbdd : BddAbove ((fun t => ‖f t‖) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  have hle : ∀ t ∈ Icc a b, ‖f t‖ ≤ M := fun t ht => le_csSup hbdd (mem_image_of_mem _ ht)
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hle a (left_mem_Icc.mpr hab.le))
  have hint : ∫ t in a..b, ‖f t‖ ^ 2 ≤ ∫ _ in a..b, M ^ 2 := by
    apply intervalIntegral.integral_mono_on hab.le
    · exact (hf.norm.pow 2).intervalIntegrable_of_Icc hab.le
    · exact intervalIntegrable_const
    · intro t ht
      exact pow_le_pow_left₀ (norm_nonneg _) (hle t ht) 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  calc Real.sqrt (∫ t in a..b, ‖f t‖ ^ 2) ≤ Real.sqrt ((b - a) * M ^ 2) :=
        Real.sqrt_le_sqrt hint
    _ = Real.sqrt (b - a) * M := by rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hM]

end

end MetaMathlibExt
