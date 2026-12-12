/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary inequalities for Talagrand's variance bound

Two real inequalities in a parameter `L ≥ 0` (later `L = log (‖g‖₂ / ‖g‖₁)`):

* the level weight `1 / k` of a nonempty set of size `k` splits as
  `1 / k ≤ 2 / (1 + L) + √2 · 2^{L/2} · 2^{-k}`;
* the cost of the second term is small: `√2 · 2^{L/2} · e^{-2L/3} ≤ 3 / (1 + L)`.

Powers `2^{L/2}` are written `exp (L * log 2 / 2)`.

## Main results

* `Cslib.TalagrandVariance.one_div_le_two_div_add_mul_half_pow`: the level-weight split.
* `Cslib.TalagrandVariance.sqrt_two_mul_exp_le`: the cost bound.
-/

@[expose] public section

namespace Cslib.TalagrandVariance

/-- **Level-weight split.** For `k ≥ 1` and `L ≥ 0`,
`1 / k ≤ 2 / (1 + L) + √2 · 2^{L/2} · (1/2)^k`, with `2^{L/2} = exp (L log 2 / 2)`. -/
theorem one_div_le_two_div_add_mul_half_pow {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 0 ≤ L) :
    (1 : ℝ) / k ≤
      2 / (1 + L) + Real.sqrt 2 * Real.exp (L * Real.log 2 / 2) * (1 / 2 : ℝ) ^ k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hL1 : 0 < 1 + L := by linarith
  have hA : 0 ≤ 2 / (1 + L) := by positivity
  have hB : 0 ≤ Real.sqrt 2 * Real.exp (L * Real.log 2 / 2) * (1 / 2 : ℝ) ^ k := by positivity
  rcases le_or_gt (1 + L) (2 * (k : ℝ)) with h | h
  · have : (1 : ℝ) / k ≤ 2 / (1 + L) := by
      rw [div_le_div_iff₀ hk0 hL1]
      linarith
    linarith
  · have hlog := Real.log_pos one_lt_two
    have hs : Real.sqrt 2 = Real.exp (Real.log 2 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]
      congr 1
      ring
    have hp : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
      rw [show -((k : ℝ) * Real.log 2) = k * (-Real.log 2) by ring, Real.exp_nat_mul,
        Real.exp_neg, Real.exp_log two_pos, one_div]
    have h1 : 1 ≤ Real.sqrt 2 * Real.exp (L * Real.log 2 / 2) * (1 / 2 : ℝ) ^ k := by
      rw [hs, hp, ← Real.exp_add, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [mul_nonneg hlog.le (sub_nonneg.2 h.le)]
    have h2 : (1 : ℝ) / k ≤ 1 := (div_le_one hk0).mpr (by exact_mod_cast hk)
    linarith

/-- **Cost bound.** For `L ≥ 0`, `√2 · 2^{L/2} · e^{-2L/3} ≤ 3 / (1 + L)`, with
`2^{L/2} = exp (L log 2 / 2)`. -/
theorem sqrt_two_mul_exp_le {L : ℝ} (hL : 0 ≤ L) :
    Real.sqrt 2 * Real.exp (L * Real.log 2 / 2) * Real.exp (-(2 * L / 3)) ≤ 3 / (1 + L) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 / 3 - Real.log 2 / 2 := ⟨_, rfl⟩
  have hc4 : 1 / 4 < c := by
    have := Real.log_two_lt_d9
    norm_num at this
    rw [hc]
    linarith
  have hL1 : 0 < 1 + L := by linarith
  have hcL : 0 ≤ c * L := mul_nonneg (by linarith) hL
  have hq := Real.quadratic_le_exp_of_nonneg hcL
  have hEpos := Real.exp_pos (c * L)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hE : Real.exp (L * Real.log 2 / 2) * Real.exp (-(2 * L / 3)) = (Real.exp (c * L))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg, hc]
    congr 1
    ring
  have key : Real.sqrt 2 * (1 + L) ≤ 3 * Real.exp (c * L) := by
    nlinarith [mul_le_mul_of_nonneg_right hs.le hL1.le, sq_nonneg (c * L - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * c - 1) hL]
  rw [mul_assoc, hE, le_div_iff₀ hL1]
  calc Real.sqrt 2 * (Real.exp (c * L))⁻¹ * (1 + L)
      = Real.sqrt 2 * (1 + L) / Real.exp (c * L) := by rw [div_eq_mul_inv]; ring
    _ ≤ 3 := (div_le_iff₀ hEpos).mpr key

end Cslib.TalagrandVariance
