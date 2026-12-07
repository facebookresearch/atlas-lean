/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Return to the initial ray for curves of angular speed bounded away from zero

A differentiable curve `q : ℝ → ℂ` that avoids `0` turns about `0` at the angular speed
`Im (q' / q)`, the rate of change of a continuous choice of its argument. This module proves that
if `q` has a derivative `q'` on `[0, ∞)` (one-sided at `0`) that is continuous there, and its
angular speed has absolute value at least `κ > 0` there, then `q` comes back to the ray from `0`
through `q 0` within the time `2π / κ`. Applied to the offset of a solution of a planar system
from an equilibrium, this is the first step of the usual proof that an orbit turning around the
equilibrium on a level set of a first integral is closed.

## Main results

* `exists_pos_mul_eq_of_le_abs_im_div`: let `q : ℝ → ℂ` have the derivative `q' t` within
  `[0, ∞)` at every `t ≥ 0`, with `q'` continuous on `[0, ∞)`, and let the angular speed
  `|Im (q' t / q t)|` be at least `κ > 0` at every `t ≥ 0` (so `q t ≠ 0`, as `q' t / 0 = 0`). Then
  `q T = r q 0` for some `T` with `0 < T ≤ 2π / κ` and some `r > 0`.

## Implementation notes

With `L(t) = ∫₀ᵗ q'/q`, the function `q e^{-L}` has derivative zero on `[0, ∞)`, so
`q(t) = q(0) e^{L(t)}`. The angular speed is continuous and never zero, so it has constant sign
by the intermediate value theorem. If it is at least `κ`, then `Im L(t) ≥ κ t`, so
`Im L(T) = 2π` at some `T` with `0 < T ≤ 2π / κ`, where `e^{L(T)}` is the positive real
`e^{Re L(T)}`; the case of a negative angular speed follows by complex conjugation.
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

-- The case of a positive angular speed.
private theorem exists_pos_mul_eq_of_le_im_div {q q' : ℝ → ℂ}
    (hq : ∀ t, 0 ≤ t → HasDerivWithinAt q (q' t) (Ici 0) t) (hq' : ContinuousOn q' (Ici 0))
    (hne : ∀ t, 0 ≤ t → q t ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hspeed : ∀ t, 0 ≤ t → κ ≤ (q' t / q t).im) :
    ∃ T, 0 < T ∧ T ≤ 2 * Real.pi / κ ∧ ∃ r : ℝ, 0 < r ∧ q T = r * q 0 := by
  have hqc : ContinuousOn q (Ici 0) := fun t ht => (hq t ht).continuousWithinAt
  have hw : ContinuousOn (fun t => q' t / q t) (Ici 0) := hq'.div hqc hne
  -- The angular velocity, extended to `t < 0` by its value at `0`, and its primitive `L`.
  set W : ℝ → ℂ := fun t => q' (max t 0) / q (max t 0) with hW_def
  have hWc : Continuous W :=
    hw.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  set L : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, W s with hL_def
  have hL : ∀ t, HasDerivAt L (W t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hWc.intervalIntegrable 0 t)
      (hWc.stronglyMeasurableAtFilter _ _) hWc.continuousAt
  have hL0 : L 0 = 0 := by simp [hL_def]
  -- `q e^{-L}` is constant on `[0, ∞)`, so `q t = q 0 e^{L t}`.
  have hE : ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun s => q s * Complex.exp (-L s)) 0 (Ici 0) t := by
    intro t ht
    have h := (hq t ht).mul (hL t).neg.cexp.hasDerivWithinAt
    convert h using 1
    simp only [hW_def, max_eq_left ht]
    field_simp [hne t ht]
    ring
  have hqL : ∀ t, 0 ≤ t → q t = q 0 * Complex.exp (L t) := by
    intro t ht
    have h := constant_of_has_deriv_right_zero (f := fun s => q s * Complex.exp (-L s))
      (a := 0) (b := t) (fun s hs => (hE s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (hE s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
    simp only [hL0, neg_zero, Complex.exp_zero, mul_one] at h
    rw [← h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  -- `Im L` grows at least at the rate `κ`, so it reaches `2π` at some `T ∈ (0, 2π / κ]`.
  have hIm : ∀ t, HasDerivAt (fun s => (L s).im) (W t).im t := fun t =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hL t)
  have hκW : ∀ t, κ ≤ (W t).im := fun t => hspeed (max t 0) (le_max_right t 0)
  have hgrow := mul_sub_le_image_sub_of_le_deriv (fun t => (hIm t).differentiableAt)
    (fun t => by rw [(hIm t).deriv]; exact hκW t) (by positivity : (0 : ℝ) ≤ 2 * Real.pi / κ)
  rw [sub_zero, hL0, Complex.zero_im, sub_zero, mul_div_cancel₀ _ hκ.ne'] at hgrow
  obtain ⟨T, hT, hTL⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi / κ)
    (fun t _ => (hIm t).continuousAt.continuousWithinAt)
    ⟨by rw [hL0, Complex.zero_im]; positivity, hgrow⟩
  have hTL' : (L T).im = 2 * Real.pi := hTL
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [hL0, Complex.zero_im] at hTL'
    exact Real.pi_pos.ne' (by linarith)
  refine ⟨T, lt_of_le_of_ne hT.1 (Ne.symm hT0), hT.2, Real.exp (L T).re, Real.exp_pos _, ?_⟩
  -- At `T`, `e^{L T} = e^{Re L T} e^{2π i} = e^{Re L T}`.
  have hexp : Complex.exp (L T) = (Real.exp (L T).re : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (L T), hTL', Complex.exp_add]
    rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one, Complex.ofReal_exp]
  rw [hqL T hT.1, hexp, mul_comm]

/-- **A curve turning at angular speed bounded away from zero returns to its initial ray.** Let
`q : ℝ → ℂ` have the derivative `q' t` within `[0, ∞)` at every `t ≥ 0`, with `q'` continuous on
`[0, ∞)`, and let `κ > 0` bound the angular speed `|Im (q' t / q t)|` from below at every `t ≥ 0`
(so `q t ≠ 0` for every `t ≥ 0`, as `q' t / 0 = 0`). Then there are `T` with `0 < T ≤ 2π / κ` and
`r > 0` with `q T = r q 0`: the curve comes back to the ray from `0` through `q 0`.

Source: derived here. -/
theorem exists_pos_mul_eq_of_le_abs_im_div {q q' : ℝ → ℂ}
    (hq : ∀ t, 0 ≤ t → HasDerivWithinAt q (q' t) (Ici 0) t) (hq' : ContinuousOn q' (Ici 0))
    {κ : ℝ} (hκ : 0 < κ) (hspeed : ∀ t, 0 ≤ t → κ ≤ |(q' t / q t).im|) :
    ∃ T, 0 < T ∧ T ≤ 2 * Real.pi / κ ∧ ∃ r : ℝ, 0 < r ∧ q T = r * q 0 := by
  -- The speed bound forces `q t ≠ 0`, as `q' t / 0 = 0`.
  have hne : ∀ t, 0 ≤ t → q t ≠ 0 := fun t ht h => by
    have := hspeed t ht
    rw [h, div_zero, Complex.zero_im, abs_zero] at this
    exact hκ.not_ge this
  have hqc : ContinuousOn q (Ici 0) := fun t ht => (hq t ht).continuousWithinAt
  have hg : ContinuousOn (fun t => (q' t / q t).im) (Ici 0) :=
    Complex.continuous_im.comp_continuousOn (hq'.div hqc hne)
  -- The angular speed never vanishes, so it keeps the sign it has at `0`.
  have hsign : ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → 0 < (q' t / q t).im → 0 < (q' s / q s).im := by
    intro t ht s hs hpos
    by_contra hneg
    push Not at hneg
    have hzero : ∃ u, 0 ≤ u ∧ (q' u / q u).im = 0 := by
      rcases le_total t s with hts | hst
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hts (hg.mono fun u hu => ht.trans hu.1)
          ⟨hneg, hpos.le⟩
        exact ⟨u, ht.trans hu.1, hu0⟩
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hst (hg.mono fun u hu => hs.trans hu.1)
          ⟨hneg, hpos.le⟩
        exact ⟨u, hs.trans hu.1, hu0⟩
    obtain ⟨u, hu, hu0⟩ := hzero
    have := hspeed u hu
    rw [hu0, abs_zero] at this
    exact hκ.not_ge this
  rcases lt_or_gt_of_ne (show (q' 0 / q 0).im ≠ 0 from fun h => by
    have := hspeed 0 le_rfl
    rw [h, abs_zero] at this
    exact hκ.not_ge this) with hneg0 | hpos0
  · -- A negative angular speed: conjugate.
    have hneg : ∀ t, 0 ≤ t → (q' t / q t).im < 0 := fun t ht => by
      by_contra h
      push Not at h
      rcases h.lt_or_eq with h | h
      · exact (hsign t ht 0 le_rfl h).not_gt hneg0
      · have := hspeed t ht
        rw [← h, abs_zero] at this
        exact hκ.not_ge this
    obtain ⟨T, hT, hTκ, r, hr, hqT⟩ := exists_pos_mul_eq_of_le_im_div
      (q := fun t => star (q t)) (q' := fun t => star (q' t)) (fun t ht => (hq t ht).star)
      (continuous_star.comp_continuousOn hq') (fun t ht => star_ne_zero.2 (hne t ht)) hκ
      (fun t ht => by
        have h := hspeed t ht
        rw [abs_of_neg (hneg t ht)] at h
        rw [← star_div₀, Complex.star_def, Complex.conj_im]
        exact h)
    refine ⟨T, hT, hTκ, r, hr, ?_⟩
    have h := congrArg star hqT
    simpa [Complex.star_def, Complex.conj_ofReal] using h
  · have hpos : ∀ t, 0 ≤ t → 0 < (q' t / q t).im := fun t ht => hsign 0 le_rfl t ht hpos0
    exact exists_pos_mul_eq_of_le_im_div hq hq' hne hκ fun t ht => by
      have h := hspeed t ht
      rwa [abs_of_pos (hpos t ht)] at h

end MathlibExt.Analysis.ODE
