/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionPaddedDrivers
public import MathlibExt.Probability.Process.ReactionClockTranslate
public import MathlibExt.Probability.Process.ReactionTimeChangeUniqueness

/-! # The original reaction path solves the equation driven by the padded cell -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonStoppingLine PoissonProcess

-- The pathwise properties needed for the drivers of an integer reaction equation.
def GoodCountFamily {ι : Type*} (w : ι → ℝ≥0 → ℕ) : Prop :=
  ∀ i, Monotone (w i) ∧ IsRightContinuous (w i) ∧ w i 0 = 0

lemma goodCountFamily_paddedReactionDrivers {ι Ω : Type*} {d : ℕ} {s T : ℝ≥0} (hs : s ≤ T)
    (N : ι → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X : Ω → ℝ≥0 → Fin d → ℝ)
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ω : Ω) (pad : ι → ℝ≥0 → ℕ)
    (hN : GoodCountFamily (fun i t ↦ N i t ω)) (hPad : GoodCountFamily pad) :
    GoodCountFamily (paddedReactionDrivers hs (observedReactionHistory N I X r T ω, pad)) := by
  intro i
  let a := intensityClock (r i ∘ X ω) 0 s
  let b := intensityClock (r i ∘ X ω) 0 T
  let p (v : ℝ≥0) := N i (min b v) ω
  have hp : (fun v ↦ readAt (fun q ↦ N i q ω, min b v)) = p :=
    funext fun v ↦ readAt_eq_apply (hN i).2.1 (min b v)
  have he : paddedReactionDrivers hs (observedReactionHistory N I X r T ω, pad) i =
      padCountWindow a b p (pad i) := by
    change padCountWindow a b (fun v ↦ readAt (fun q ↦ N i q ω, min b v)) (pad i) = _
    rw [hp]
  rw [he]
  have hR : IsRightContinuous p := rightContinuous_cap (hN i).2.1 b
  have hm : Monotone p := fun _ _ h ↦ (hN i).1 (min_le_min_left b h)
  exact ⟨monotone_padCountWindow hm (hPad i).1 hR (hPad i).2.1 a b,
    rightContinuous_padCountWindow hR (hPad i).2.1 a b,
    padCountWindow_zero hR (hPad i).2.1 (hPad i).2.2 a b⟩

-- The original segment is a solution with the padded drivers. Keep all operational counts
-- consumed up to the right boundary of a physical interval, and fill the unused tails. Once the
-- physical interval is translated to zero, the original state satisfies its time-change equation
-- using the padded cell's drivers and the actual state at the left boundary.
--
-- Source: derived here by translating the equation and using agreement on the consumed prefix.
theorem time_change_on_padded_cell {ι Ω : Type*} [Fintype ι] {d : ℕ}
    (N : ι → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X : Ω → ℝ≥0 → Fin d → ℝ)
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (ω : Ω)
    {s T : ℝ≥0} (hs : s ≤ T) (pad : ι → ℝ≥0 → ℕ)
    (hm : ∀ i, Monotone (fun t ↦ N i t ω))
    (hn : ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    (hpad : ∀ i, IsRightContinuous (pad i)) (hzero : ∀ i, pad i 0 = 0)
    (hI : ∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (he : ∀ t ∈ Icc 0 T, X ω t = integerVector d (I ω) +
      ∑ i, N i (intensityClock (r i ∘ X ω) 0 t) ω • integerVector d (ζ i)) :
    let W := paddedReactionDrivers hs (observedReactionHistory N I X r T ω, pad)
    let U (t : ℝ≥0) := X ω (s + t)
    ∀ t ∈ Icc 0 (T - s), U t = X ω s +
      ∑ i, W i (intensityClock (r i ∘ U) 0 t) • integerVector d (ζ i) := by
  intro W U t ht
  have hst : s ≤ s + t := le_add_of_nonneg_right zero_le
  have htT : s + t ≤ T := (add_le_add_right ht.2 s).trans_eq (add_tsub_cancel_of_le hs)
  have hI' (i : ι) := (hI i).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT))
  have Ha (i : ι) : intensityClock (r i ∘ U) 0 t = intensityClock (r i ∘ X ω) s (s + t) :=
    intensityClock_translate (r i ∘ X ω) s t
  have heq (i : ι) : W i (intensityClock (r i ∘ X ω) s (s + t)) =
      shiftCount (fun v ↦ N i v ω) (intensityClock (r i ∘ X ω) 0 s)
        (intensityClock (r i ∘ X ω) s (s + t)) := by
    apply paddedReactionDrivers_eqOn_consumed hs N I X r ω pad hn hpad hzero hI i
    have hI'' := (hI i).mono_set (Icc_subset_Icc_left (NNReal.coe_nonneg s))
    exact (monotoneOn_intensityClock hI'') ⟨hst, htT⟩ ⟨hs, le_rfl⟩ htT
  change X ω (s + t) = _
  rw [reaction_time_change_after_cut (X ω) (integerVector d (I ω)) hst
    (fun i v ↦ N i v ω) r (fun i ↦ integerVector d (ζ i)) hm hI'
    (he s ⟨zero_le, hs⟩) (he (s + t) ⟨zero_le, htT⟩)]
  simp only [Ha, heq]

end ProbabilityTheory.ReactionTimeChange
