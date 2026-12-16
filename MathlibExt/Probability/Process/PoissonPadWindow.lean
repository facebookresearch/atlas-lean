/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonMeasurableThreshold

/-! # Measurable replacement of the count path after an observed clock interval -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal Topology

namespace ProbabilityTheory.PoissonProcess

lemma rightContinuous_cap {E : Type*} [TopologicalSpace E] {w : ℝ≥0 → E}
    (hR : IsRightContinuous w) (u : ℝ≥0) : IsRightContinuous (fun t ↦ w (min u t)) := by
  intro t
  by_cases h : t < u
  · refine (hR t).congr_of_eventuallyEq ?_ (by rw [min_eq_right h.le])
    have he : ∀ᶠ v in 𝓝[Ioi t] t, v < u :=
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds h)
    exact he.mono fun v hv ↦ congrArg w (min_eq_right hv.le)
  · have hle : u ≤ t := le_of_not_gt h
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ ↦ w u) ?_
      (by rw [min_eq_left hle])
    have he : ∀ᶠ v in 𝓝[Ioi t] t, v ∈ Ioi t := self_mem_nhdsWithin
    exact he.mono fun v hv ↦ congrArg w (min_eq_left (hle.trans hv.le))

lemma rightContinuous_shiftCount {w : ℝ≥0 → ℕ} (hw : IsRightContinuous w) (c : ℝ≥0) :
    IsRightContinuous (fun t ↦ w (c + t) - w c) := by
  apply IsRightContinuous.continuous_comp (g := fun n ↦ n - w c) _ continuous_of_discreteTopology
  intro t
  refine (hw (c + t)).comp (continuous_const.add continuous_id).continuousWithinAt ?_
  intro u hu
  change t < u at hu
  change c + t < c + u
  exact add_lt_add_right hu c

-- Reconstruct a driver's counts from clock `a` through `b` using the stopped prefix `p`; append
-- counts from `v` after the retained interval of length `b - a`.
noncomputable def padCountWindow (a b : ℝ≥0) (p v : ℝ≥0 → ℕ) (t : ℝ≥0) : ℕ :=
  readAt (p, a + min (b - a) t) - readAt (p, a) + readAt (v, t - (b - a))

lemma measurable_padCountWindow {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → ℝ≥0}
    {p v : Ω → ℝ≥0 → ℕ} (ha : Measurable a) (hb : Measurable b)
    (hp : Measurable p) (hv : Measurable v) :
    Measurable (fun ω t ↦ padCountWindow (a ω) (b ω) (p ω) (v ω) t) := by
  apply Measurable.of_eval
  intro t
  have hc : Measurable (fun ω ↦ b ω - a ω) := hb.sub ha
  have h₁ : Measurable (fun ω ↦ readAt (p ω, a ω + min (b ω - a ω) t)) :=
    measurable_readAt.comp (hp.prodMk (ha.add (hc.min measurable_const)))
  have h₂ : Measurable (fun ω ↦ readAt (p ω, a ω)) := measurable_readAt.comp (hp.prodMk ha)
  have h₃ : Measurable (fun ω ↦ readAt (v ω, t - (b ω - a ω))) :=
    measurable_readAt.comp (hv.prodMk (measurable_const.sub hc))
  exact (h₁.sub h₂).add h₃

-- Padding a clock interval with its original future preserves its shifted counts. The stopped
-- prefix through `b` and the true shifted future from `b` reconstruct the full count path shifted
-- from `a`, provided `a ≤ b`.
--
-- Source: derived here by adding the nonnegative count increments across the split.
theorem padCountWindow_eq_shift {w : ℝ≥0 → ℕ} (hm : Monotone w) (hR : IsRightContinuous w)
    {a b : ℝ≥0} (hab : a ≤ b) (t : ℝ≥0) :
    padCountWindow a b (fun s ↦ w (min b s)) (fun s ↦ w (b + s) - w b) t =
      w (a + t) - w a := by
  have hread : a + (b - a) = b := add_tsub_cancel_of_le hab
  have hp : a + min (b - a) t ≤ b :=
    (add_le_add_right (min_le_left (b - a) t) a).trans_eq hread
  unfold padCountWindow
  rw [readAt_eq_apply (rightContinuous_cap hR b), readAt_eq_apply (rightContinuous_cap hR b),
    readAt_eq_apply (rightContinuous_shiftCount hR b), min_eq_right hp, min_eq_right hab]
  by_cases ht : t ≤ b - a
  · rw [min_eq_right ht, tsub_eq_zero_of_le ht, add_zero, Nat.sub_self, add_zero]
  · rw [min_eq_left (le_of_not_ge ht), hread]
    have he : b + (t - (b - a)) = a + t := by
      calc
        _ = (a + (b - a)) + (t - (b - a)) := by rw [hread]
        _ = a + t := by rw [add_assoc, add_tsub_cancel_of_le (le_of_not_ge ht)]
    rw [he]
    have h₁ := hm hab
    have h₂ : w b ≤ w (a + t) := hm (he ▸ le_add_of_nonneg_right zero_le)
    omega

lemma padCountWindow_agrees_before {w : ℝ≥0 → ℕ} (hR : IsRightContinuous w)
    {v : ℝ≥0 → ℕ} (hv : IsRightContinuous v) (hv0 : v 0 = 0) {a b t : ℝ≥0}
    (hab : a ≤ b) (ht : t ≤ b - a) :
    padCountWindow a b (fun s ↦ w (min b s)) v t = w (a + t) - w a := by
  have h : a + t ≤ b := (add_le_add_right ht a).trans_eq (add_tsub_cancel_of_le hab)
  simp only [padCountWindow, min_eq_right ht, tsub_eq_zero_of_le ht,
    readAt_eq_apply (rightContinuous_cap hR b), readAt_eq_apply hv,
    min_eq_right h, min_eq_right hab, hv0, add_zero]

lemma rightContinuous_comp_monotone {E : Type*} [TopologicalSpace E] {w : ℝ≥0 → E}
    (hw : IsRightContinuous w) {g : ℝ≥0 → ℝ≥0} (hm : Monotone g) (hg : Continuous g) :
    IsRightContinuous (w ∘ g) := by
  rw [isRightContinuous_iff_continuousWithinAt_Ici] at hw ⊢
  intro t
  exact (hw (g t)).comp hg.continuousWithinAt (fun _ hu ↦ hm hu)

lemma monotone_padCountWindow {p v : ℝ≥0 → ℕ} (hp : Monotone p) (hv : Monotone v)
    (hpR : IsRightContinuous p) (hvR : IsRightContinuous v) (a b : ℝ≥0) :
    Monotone (padCountWindow a b p v) := by
  intro s t hst
  simp only [padCountWindow, readAt_eq_apply hpR, readAt_eq_apply hvR]
  exact add_le_add
    (Nat.sub_le_sub_right (hp (add_le_add_right (min_le_min_left _ hst) _)) _)
    (hv (tsub_le_tsub_right hst _))

lemma rightContinuous_padCountWindow {p v : ℝ≥0 → ℕ}
    (hp : IsRightContinuous p) (hv : IsRightContinuous v) (a b : ℝ≥0) :
    IsRightContinuous (padCountWindow a b p v) := by
  have h₁ : IsRightContinuous (fun t ↦ p (a + min (b - a) t) - p a) :=
    (rightContinuous_comp_monotone hp
      (fun _ _ h ↦ add_le_add_right (min_le_min_left _ h) _)
      (continuous_const.add (continuous_const.min continuous_id))).continuous_comp
      (g := fun x ↦ x - p a) continuous_of_discreteTopology
  have h₂ : IsRightContinuous (fun t ↦ v (t - (b - a))) :=
    rightContinuous_comp_monotone hv (fun _ _ h ↦ tsub_le_tsub_right h _)
      (continuous_id.sub continuous_const)
  have he : padCountWindow a b p v = fun t ↦ p (a + min (b - a) t) - p a + v (t - (b - a)) := by
    funext t
    simp only [padCountWindow, readAt_eq_apply hp, readAt_eq_apply hv]
  rw [he]
  exact h₁.continuous_comp₂ h₂ continuous_add

lemma padCountWindow_zero {p v : ℝ≥0 → ℕ} (hp : IsRightContinuous p)
    (hv : IsRightContinuous v) (h₀ : v 0 = 0) (a b : ℝ≥0) : padCountWindow a b p v 0 = 0 := by
  simp [padCountWindow, readAt_eq_apply hp, readAt_eq_apply hv, h₀]

end ProbabilityTheory.PoissonProcess
