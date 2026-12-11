/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Normalized quartic compositions

The unit-disc injectivity theorem generalizes Proposition 1 of Jimmy Dillies,
*Univalence of a certain quartic function* (arXiv:1803.03098v3), by adapting the
factorization in a prior formalization of Dillies's paper,
`FormalizedPapers/Analysis/Dillies2018/QuarticUnivalence/Main.lean`.
-/

namespace Complex

/-- The composition of `z ↦ (z + 1) ^ 2` with the quadratic
`u ↦ (u ^ 2 + c * u - (1 + c)) / (4 + 2 * c)`, normalized at zero for `1 ≤ c`.
At `c = -2` the totalized division gives the zero function. -/
@[expose] public noncomputable def normalizedQuarticComposition (c : ℝ) (z : ℂ) : ℂ :=
  (((z + 1) ^ 2) ^ 2 + (c : ℂ) * (z + 1) ^ 2 - (1 + (c : ℂ))) / (4 + 2 * (c : ℂ))

/-- The normalized quartic composition vanishes at zero. -/
@[simp] public theorem normalizedQuarticComposition_zero (c : ℝ) :
    normalizedQuarticComposition c 0 = 0 := by
  simp [normalizedQuarticComposition]

/-- The complex derivative of the normalized quartic composition at `z` is
`2 * (z + 1) * (2 * (z + 1) ^ 2 + c) / (4 + 2 * c)`, for real `c` and complex `z`, with the
totalised convention (value `0`) at `c = -2`. -/
public theorem hasDerivAt_normalizedQuarticComposition (c : ℝ) (z : ℂ) :
    HasDerivAt (normalizedQuarticComposition c)
      (2 * (z + 1) * (2 * (z + 1) ^ 2 + (c : ℂ)) / (4 + 2 * (c : ℂ))) z := by
  have hsquare : HasDerivAt (fun w : ℂ ↦ (w + 1) ^ 2) (2 * (z + 1)) z := by
    convert ((hasDerivAt_id z).add_const (1 : ℂ)).pow 2 using 1
    · rfl
    · simp
  have h := (((hsquare.pow 2).add (hsquare.const_mul (c : ℂ))).sub_const (1 + (c : ℂ))).div_const
    (4 + 2 * (c : ℂ))
  convert h using 1
  · rfl
  · simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring

private theorem quarticComposition_denominator_ne_zero {c : ℝ} (hc : 1 ≤ c) :
    (4 + 2 * (c : ℂ)) ≠ 0 := by
  have h : (4 + 2 * c : ℝ) ≠ 0 := by linarith
  exact_mod_cast h

/-- For `1 ≤ c`, the normalized quartic composition has derivative one at zero. -/
public theorem deriv_normalizedQuarticComposition_zero {c : ℝ} (hc : 1 ≤ c) :
    deriv (normalizedQuarticComposition c) 0 = 1 := by
  rw [(hasDerivAt_normalizedQuarticComposition c 0).deriv]
  simp only [zero_add, one_pow, mul_one]
  apply (div_eq_iff (quarticComposition_denominator_ne_zero hc)).2
  ring

private theorem neg_one_lt_re_of_mem_unitBall {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -1 < z.re := by
  have hnorm : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact (abs_lt.mp ((abs_re_le_norm z).trans_lt hnorm)).1

private theorem neg_half_lt_re_add_one_sq_of_mem_unitBall {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : -(1 / 2 : ℝ) < ((z + 1) ^ 2).re := by
  have hnorm : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [← normSq_eq_norm_sq, normSq_apply] at hsq
  simp only [pow_two, mul_re, add_re, one_re, add_im, one_im, add_zero]
  nlinarith [sq_nonneg (z.re + 1 / 2)]

/-- For every real parameter `1 ≤ c`, the normalized quartic composition is injective on the
open unit disc. -/
public theorem injOn_normalizedQuarticComposition {c : ℝ} (hc : 1 ≤ c) :
    Set.InjOn (normalizedQuarticComposition c) (Metric.ball (0 : ℂ) 1) := by
  intro z hz w hw heq
  have hnum := (div_left_inj₀ (quarticComposition_denominator_ne_zero hc)).mp
    (show normalizedQuarticComposition c z = normalizedQuarticComposition c w from heq)
  have hfac : (z - w) * (z + w + 2) * ((z + 1) ^ 2 + (w + 1) ^ 2 + (c : ℂ)) = 0 := by
    linear_combination hnum
  rcases mul_eq_zero.mp hfac with hfirst | hthird
  · rcases mul_eq_zero.mp hfirst with hdiag | hsum
    · exact sub_eq_zero.mp hdiag
    · exfalso
      have hre : z.re + w.re + 2 = 0 := by simpa using congrArg Complex.re hsum
      linarith [neg_one_lt_re_of_mem_unitBall hz, neg_one_lt_re_of_mem_unitBall hw]
  · exfalso
    have hre : ((z + 1) ^ 2).re + ((w + 1) ^ 2).re + c = 0 := by
      simpa only [add_re, ofReal_re, zero_re] using congrArg Complex.re hthird
    linarith [neg_half_lt_re_add_one_sq_of_mem_unitBall hz,
      neg_half_lt_re_add_one_sq_of_mem_unitBall hw]

end Complex
