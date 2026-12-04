/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rank integration and the top-tail boundary term

For the second-smallest of `n+2` uniform quantiles, the rank density is
`(n+2)(n+1) q (1-q)^n`. Multiplying by a value quantile `R(q)/q` gives the
weighted revenue integral below. Integration by parts compares it to the
slope at the smallest quantile and retains the boundary term at `0+`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

/-- The analytic rank identity, stated for a continuous endpoint extension of the
raw revenue curve. The two-sided value at `1` is irrelevant because the weight is zero. -/
theorem integral_secondRankRevenue_eq (n : ℕ) {r s : ℝ → ℝ}
    (hr : ContinuousOn r (Icc (0 : ℝ) 1))
    (hs : IntervalIntegrable s volume 0 1)
    (hderiv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt r (s q) (Ioi q) q) :
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * (∫ q in (0 : ℝ)..1, r q * (1 - q) ^ n) =
      ((n : ℝ) + 2) * r 0 +
        ((n : ℝ) + 2) * (∫ q in (0 : ℝ)..1, s q * (1 - q) ^ (n + 1)) := by
  let w (q : ℝ) := (1 - q) ^ (n + 1)
  let w' (q : ℝ) := -((n : ℝ) + 1) * (1 - q) ^ n
  have hw : Continuous w := (continuous_const.sub continuous_id).pow _
  have hw' : Continuous w' := continuous_const.mul ((continuous_const.sub continuous_id).pow _)
  have hwd (q : ℝ) : HasDerivAt w (w' q) q := by
    have h := ((hasDerivAt_id q).const_sub 1).pow (n + 1)
    refine h.congr_deriv ?_
    simp only [w', id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hu : ContinuousOn r [[(0 : ℝ), 1]] := by rwa [uIcc_of_le zero_le_one]
  have hd : ∀ q ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivWithinAt r (s q) (Ioi q) q := by
    simpa using hderiv
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (v := w) (v' := w') hu hw.continuousOn hd
    (fun q _ => (hwd q).hasDerivWithinAt) hs (hw'.intervalIntegrable 0 1)
  have hw0 : w 0 = 1 := by simp [w]
  have hw1 : w 1 = 0 := by simp [w]
  rw [hw0, hw1, mul_zero, mul_one, zero_sub] at hp
  have hfun : (fun q : ℝ => r q * w' q) = fun q => (-((n : ℝ) + 1)) * (r q * (1 - q)^n) := by
    funext q
    dsimp [w']
    ring
  rw [hfun, intervalIntegral.integral_const_mul] at hp
  linear_combination -((n : ℝ) + 2) * hp

/-- A linear raw revenue curve (a deterministic positive value) gives equality: the
normalized second-rank revenue agrees with its constant slope. -/
theorem constant_value_rank_eq (n : ℕ) (c : ℝ) :
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * (∫ q in (0 : ℝ)..1, (c * q) * (1-q)^n) = c := by
  have h := integral_secondRankRevenue_eq n (r := fun q => c*q) (s := fun _ => c)
    (continuous_const.mul continuous_id).continuousOn intervalIntegrable_const
    (fun q _ => (((hasDerivAt_id q).const_mul c).congr_deriv (by simp)).hasDerivWithinAt)
  simp only [mul_zero, zero_add] at h
  rw [h, intervalIntegral.integral_const_mul]
  have he : (∫ q in (0 : ℝ)..1, (1 - q) ^ (n + 1)) = 1 / ((n : ℝ) + 2) := by
    have H (q : ℝ) : HasDerivAt (fun z : ℝ => -((1-z)^(n+2)) / ((n : ℝ)+2))
        ((1-q)^(n+1)) q := by
      have hd := (((hasDerivAt_id q).const_sub 1).pow (n+2)).neg.div_const ((n : ℝ)+2)
      refine hd.congr_deriv ?_
      simp only [id_eq, show n + 2 - 1 = n + 1 by omega, Nat.cast_add, Nat.cast_ofNat]
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
      (((continuous_const.sub continuous_id).pow _).intervalIntegrable 0 1)]
    simp
    ring
  rw [he]
  have hne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- With equal revenue `R(q)=a`, the slope term vanishes but the second rank earns
`(n+2) a`. This prevents dropping the top-tail offset in the unbounded case. -/
theorem equalRevenue_rank_eq (n : ℕ) (a : ℝ) :
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * (∫ q in (0 : ℝ)..1, a * (1-q)^n) =
      ((n : ℝ) + 2) * a := by
  simpa using integral_secondRankRevenue_eq n (r := fun _ => a) (s := fun _ => 0)
    continuousOn_const intervalIntegrable_const (fun q _ => (hasDerivAt_const q a).hasDerivWithinAt)

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
