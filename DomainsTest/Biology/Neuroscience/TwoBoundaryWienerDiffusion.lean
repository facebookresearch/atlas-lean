/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.TwoBoundaryWienerDiffusion
import MathlibExt.Probability.BrownianMotion.BrownianModificationLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Checks for the two-boundary Wiener decision model -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open WantedExt.Biology.TwoBoundaryWienerDiffusionWanted

namespace DomainsTest.Biology.Neuroscience.TwoBoundaryWienerDiffusion

-- This deterministic path checks the stopping rule, not the Brownian hypothesis. Its
-- evidence touches zero at time one, never becomes negative, and returns to one at time two.
private def touch (t : ℝ) (_ : Unit) : ℝ := min 1 |t - 1| - 1

private lemma touch_value (t : ℝ≥0) :
    freeEvidence 0 1 1 touch t () = min 1 |(t : ℝ) - 1| := by simp [freeEvidence, touch]

private lemma touch_time : decisionTime 0 2 1 1 touch () = 1 := by
  classical
  let S := {t : ℝ≥0 | 0 ≤ t ∧ freeEvidence 0 1 1 touch t () ∈ (Ioo 0 2)ᶜ}
  have hit : (1 : ℝ≥0) ∈ S := by simp [S, touch_value]
  have first : sInf S = 1 := by
    apply le_antisymm (csInf_le ⟨0, fun _ _ => bot_le⟩ hit) (le_csInf ⟨1, hit⟩ ?_)
    intro t ht
    by_contra! h
    have h' : (t : ℝ) < 1 := h
    exact ht.2 (by rw [touch_value]; exact ⟨lt_min (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr
      h'.ne)), (min_le_left _ _).trans_lt (by norm_num)⟩)
  change (if ∃ t, t ∈ S then ((sInf S : ℝ≥0) : ℝ≥0∞) else ⊤) = 1
  rw [ite_eq_left ⟨1, hit⟩, first]; rfl

example : freeEvidence 0 1 1 touch 2 () = 1 ∧ absorbedEvidence 0 2 1 1 touch 2 () = 0 := by
  constructor
  · norm_num [touch_value]
  · change freeEvidence 0 1 1 touch ((min (2 : ℝ≥0∞) (decisionTime 0 2 1 1 touch ())).untopA) () = 0
    rw [touch_time, min_eq_right (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
    change freeEvidence 0 1 1 touch (1 : ℝ≥0) () = 0
    norm_num [touch_value]

-- Doubling the evidence scale, including both the starting point and barrier, cannot
-- change the exit time. This equality also holds on exceptional, discontinuous paths.
example {Ω : Type*} (v a z s : ℝ) (W : ℝ → Ω → ℝ) :
    decisionTime (2 * v) (2 * a) (2 * z) (2 * s) W = decisionTime v a z s W := by
  funext w
  have E (t : ℝ≥0) : freeEvidence (2 * v) (2 * z) (2 * s) W t w = 2 * freeEvidence v z s W t w := by
    unfold freeEvidence; ring
  have hits (t : ℝ≥0) : freeEvidence (2 * v) (2 * z) (2 * s) W t w ∈ (Ioo 0 (2 * a))ᶜ ↔
      freeEvidence v z s W t w ∈ (Ioo 0 a)ᶜ := by
    rw [E]
    apply not_congr
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have ex : (∃ t : ℝ≥0, 0 ≤ t ∧ freeEvidence (2 * v) (2 * z) (2 * s) W t w ∈ (Ioo 0 (2 * a))ᶜ) ↔
      ∃ t : ℝ≥0, 0 ≤ t ∧ freeEvidence v z s W t w ∈ (Ioo 0 a)ᶜ :=
    exists_congr fun t => and_congr_right fun _ => hits t
  simp only [decisionTime, hittingAfter_def, hits]
  split_ifs with h k k
  · rfl
  · exact (k (ex.mp h)).elim
  · exact (h (ex.mpr k)).elim
  · rfl

-- An interior path that never touches a barrier has infinite decision time.
example : decisionTime 0 2 1 1 (fun (_ : ℝ) (_ : Unit) => 0) () = ⊤ := by
  apply hittingAfter_eq_top_iff.mpr
  intro t _
  norm_num [freeEvidence]

open StatMech.SLE

-- Instantiate the construction on the continuous modification of the canonical two-sided
-- Brownian motion. The noise coefficient 2 gives variance 12 over three time units, not 6.
private noncomputable def interior :=
  twoBoundaryWienerDiffusionDecisionProcess _ brownianProductLaw (-2) 3 1 2
    (by norm_num) (by constructor <;> norm_num) (by norm_num) _
    brownianContinuousModification_isStandardBrownianMotion

example : HasLaw
    (fun w => freeEvidence (-2) 1 2 brownianContinuousModification 4 w -
      freeEvidence (-2) 1 2 brownianContinuousModification 1 w)
    (gaussianReal (-6) 12) brownianProductLaw := by
  have h := interior.property.increment_law 1 3
  norm_num at h
  exact h

example : ∀ᵐ w ∂brownianProductLaw, 0 < (interior.val w).2 := by
  filter_upwards [interior.property.initial_evidence, interior.property.finite_choice,
    interior.property.infinite_choice] with w h₀ hf hi
  apply pos_iff_ne_zero.mpr
  intro h
  have b := hf 0 (by simpa using h)
  rw [h₀] at b
  rcases hc : (interior.val w).1 with c | u
  · cases c
    · norm_num [hc] at b
    · norm_num [hc] at b
  · cases u
    have he := hi.mp hc
    simp [h] at he

-- Starting on the upper boundary makes the entire joint law a point mass, even with
-- negative drift. This tests the time and the response label together, on a real Wiener law.
example :
    let D := twoBoundaryWienerDiffusionDecisionProcess _ brownianProductLaw (-2) 3 3 2
      (by norm_num) (by constructor <;> norm_num) (by norm_num) _
      brownianContinuousModification_isStandardBrownianMotion
    HasLaw D.val (Measure.dirac (Sum.inl true, (0 : ℝ≥0∞))) brownianProductLaw := by
  intro D
  have eq := D.property.upper_start rfl
  refine ⟨D.property.measurable, ?_⟩
  rw [Measure.map_congr eq, Measure.map_const]
  simp

end DomainsTest.Biology.Neuroscience.TwoBoundaryWienerDiffusion
