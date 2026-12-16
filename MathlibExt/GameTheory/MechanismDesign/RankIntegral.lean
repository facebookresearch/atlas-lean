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

For `n+2` quantiles drawn independently, each uniform on the unit interval, the second-smallest
has density `(n+2)(n+1) q (1-q)^n` on `[0, 1]` and none outside. Weighting a curve `r` by this
density divided by `q` gives the integral `(n+2)(n+1) ∫₀¹ r(q) (1-q)^n dq`. Integration by parts
(`integral_secondRankRevenue_eq`) writes it as the boundary contribution `(n+2) r(0)` plus a slope
integral. The statements here are identities about these integrals for real functions; reading
them as expected auction payments needs an identification of bids with quantiles that is not
made in this file.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

/-- **Integration by parts against the second-rank weight.** Let `n` be a natural number, let
`r` be continuous on `[0, 1]` with right derivative `s q` at every `0 < q < 1`, and let `s` be
interval integrable on `[0, 1]`. Then
`(n+2)(n+1) ∫₀¹ r(q) (1-q)^n dq = (n+2) r(0) + (n+2) ∫₀¹ s(q) (1-q)^(n+1) dq`.
The boundary multiplier `(1-q)^(n+1)` equals `1` at `0` and vanishes at `1`, so only `r(0)`
appears; continuity of `r` on `[0, 1]`, including at `1`, is still a hypothesis. -/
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

/-- **Linear curves.** For `r(q) = c q` with any real `c` and every natural `n`,
`(n+2)(n+1) ∫₀¹ c q (1-q)^n dq = c`: the boundary contribution is zero and the slope integral
gives `c`. For `c > 0` this is the raw revenue curve of the deterministic value `c`; that
reading is an application, not part of the statement. -/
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

/-- **Constant curves.** For the constant curve `r(q) = a` with any real `a` and every natural
`n`, `(n+2)(n+1) ∫₀¹ a (1-q)^n dq = (n+2) a`. The slope integral vanishes, and the whole value is
the boundary contribution `(n+2) r(0)` of `integral_secondRankRevenue_eq`, so that term cannot be
dropped in general. The statement concerns an integral, not a payment. For `a > 0`, the law
with value `a / q` at quantiles `0 < q ≤ 1` has revenue `a` on those quantiles. The continuous
curve here takes that right limit at zero; it is not the raw curve’s assigned value at zero. -/
theorem equalRevenue_rank_eq (n : ℕ) (a : ℝ) :
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * (∫ q in (0 : ℝ)..1, a * (1-q)^n) =
      ((n : ℝ) + 2) * a := by
  simpa using integral_secondRankRevenue_eq n (r := fun _ => a) (s := fun _ => 0)
    continuousOn_const intervalIntegrable_const (fun q _ => (hasDerivAt_const q a).hasDerivWithinAt)

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
