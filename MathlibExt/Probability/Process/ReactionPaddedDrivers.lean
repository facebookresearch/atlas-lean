/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionClockFutureLaw
public import MathlibExt.Probability.Process.PoissonPadWindow

/-! # Replacing the unused driver tails of a physical reaction interval -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonProcess PoissonStoppingLine

-- Retain the counts consumed between `s` and `T`, and pad each unused tail independently.
noncomputable def paddedReactionDrivers {ι : Type*} {d : ℕ} {s T : ℝ≥0} (hs : s ≤ T)
    (data : ((Fin d → ℤ) × (Iic T → ReactionReadings ι d)) × (ι → ℝ≥0 → ℕ)) :
    ι → ℝ≥0 → ℕ :=
  let a := data.1.2 ⟨s, hs⟩
  let b := data.1.2 ⟨T, le_rfl⟩
  fun i ↦ padCountWindow (a.2.1 i) (b.2.1 i) (b.2.2 i) (data.2 i)

lemma measurable_paddedReactionDrivers {ι : Type*} {d : ℕ} {s T : ℝ≥0} (hs : s ≤ T) :
    Measurable (paddedReactionDrivers (ι := ι) (d := d) hs) := by
  apply Measurable.of_eval
  intro i
  have h₁ : Measurable (fun data : ((Fin d → ℤ) × (Iic T → ReactionReadings ι d)) ×
      (ι → ℝ≥0 → ℕ) ↦ data.1.2 ⟨s, hs⟩) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  have h₂ : Measurable (fun data : ((Fin d → ℤ) × (Iic T → ReactionReadings ι d)) ×
      (ι → ℝ≥0 → ℕ) ↦ data.1.2 ⟨T, le_rfl⟩) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  exact measurable_padCountWindow
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp h₁)))
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp h₂)))
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp h₂)))
    ((measurable_pi_apply i).comp measurable_snd)

-- The original future reconstructs the whole driver shifted to the start of the cell. In each
-- coordinate, the observed driver interval followed by the original tail reconstructs all counts
-- after the starting clock reading. The two physical times have finite clocks.
--
-- Source: derived here by recovering the stopped counts and recombining the two pieces.
theorem paddedReactionDrivers_eq_future {ι Ω : Type*} {d : ℕ} {s T : ℝ≥0} (hs : s ≤ T)
    (N : ι → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X : Ω → ℝ≥0 → Fin d → ℝ)
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ω : Ω)
    (hm : ∀ i, Monotone (fun t ↦ N i t ω))
    (hR : ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    (hI : ∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) :
    let c (T' : ℝ≥0) (i : ι) := intensityClock (r i ∘ X ω) 0 T'
    paddedReactionDrivers hs (observedReactionHistory N I X r T ω, future N (c T) ω) =
      future N (c s) ω := by
  intro c
  funext i t
  have hp : (fun v ↦ readAt (fun j ↦ N i j ω, min (c T i) v)) =
      fun v ↦ N i (min (c T i) v) ω :=
    funext fun v ↦ readAt_eq_apply (hR i) (min (c T i) v)
  have hle : c s i ≤ c T i :=
    (monotoneOn_intensityClock (hI i)) ⟨zero_le, hs⟩ ⟨zero_le, le_rfl⟩ hs
  change padCountWindow (c s i) (c T i) (fun v ↦ readAt (fun j ↦ N i j ω, min (c T i) v))
    (fun v ↦ N i (c T i + v) ω - N i (c T i) ω) t = N i (c s i + t) ω - N i (c s i) ω
  rw [hp]
  exact padCountWindow_eq_shift (hm i) (hR i) hle t

-- A padded reaction block agrees on every consumed count. Padding changes only the tail strictly
-- beyond the integrated clock increment in each coordinate. The retained closed prefix therefore
-- also includes any event at the right physical boundary of the cell.
--
-- Source: derived here from the equality before a count-window padding point.
theorem paddedReactionDrivers_eqOn_consumed {ι Ω : Type*} {d : ℕ} {s T : ℝ≥0} (hs : s ≤ T)
    (N : ι → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X : Ω → ℝ≥0 → Fin d → ℝ)
    (r : ι → (Fin d → ℝ) → ℝ≥0) (ω : Ω) (pad : ι → ℝ≥0 → ℕ)
    (hR : ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    (hPad : ∀ i, IsRightContinuous (pad i)) (h0 : ∀ i, pad i 0 = 0)
    (hI : ∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) :
    ∀ i, EqOn (paddedReactionDrivers hs (observedReactionHistory N I X r T ω, pad) i)
      (future N (fun j ↦ intensityClock (r j ∘ X ω) 0 s) ω i)
      (Iic (intensityClock (r i ∘ X ω) s T)) := by
  intro i t ht
  let a := intensityClock (r i ∘ X ω) 0 s
  let b := intensityClock (r i ∘ X ω) 0 T
  have hp : (fun v ↦ readAt (fun j ↦ N i j ω, min b v)) = fun v ↦ N i (min b v) ω :=
    funext fun v ↦ readAt_eq_apply (hR i) (min b v)
  have hle : a ≤ b := (monotoneOn_intensityClock (hI i)) ⟨zero_le, hs⟩ ⟨zero_le, le_rfl⟩ hs
  have he : intensityClock (r i ∘ X ω) s T = b - a := by
    have hc : a + intensityClock (r i ∘ X ω) s T = b :=
      intensityClock_add_adjacent zero_le hs (hI i)
    rw [← hc, add_tsub_cancel_left]
  change padCountWindow a b (fun v ↦ readAt (fun j ↦ N i j ω, min b v)) (pad i) t =
    N i (a + t) ω - N i a ω
  rw [hp]
  change t ≤ intensityClock (r i ∘ X ω) s T at ht
  exact padCountWindow_agrees_before (hR i) (hPad i) (h0 i) hle (ht.trans_eq he)

-- Independent tail replacement preserves the joint law of a shifted driver block. Given an
-- observable history at the right boundary and independent replacement tails with the same law as
-- the original tails, the padded block has the same law jointly with that history as the original
-- driver shifted to the left boundary. An enlarged history may be used, provided both sets of
-- tails are independent of it.
--
-- Source: derived here by independent-input replacement and reconstruction of the original block.
theorem identDistrib_paddedReactionDrivers {ι Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {s T : ℝ≥0} (hs : s ≤ T) (N : ι → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ)
    (X : Ω → ℝ≥0 → Fin d → ℝ) (r : ι → (Fin d → ℝ) → ℝ≥0)
    {H : Ω → E} (hH : AEMeasurable H P)
    (obs : E → (Fin d → ℤ) × (Iic T → ReactionReadings ι d)) (ho : Measurable obs)
    (hObs : obs ∘ H =ᵐ[P] observedReactionHistory N I X r T)
    {pad : Ω → ι → ℝ≥0 → ℕ} {μ : Measure (ι → ℝ≥0 → ℕ)}
    (ci : ℝ≥0 → Ω → ι → ℝ≥0)
    (hci : ∀ t ω i, ci t ω i = intensityClock (r i ∘ X ω) 0 t)
    (hV : HasLaw (fun ω ↦ future N (ci T ω) ω) μ P) (hPad : HasLaw pad μ P)
    (hInd : IndepFun H (fun ω ↦ future N (ci T ω) ω) P) (hIndPad : IndepFun H pad P)
    (h : ∀ᵐ ω ∂P, (∀ i, Monotone (fun t ↦ N i t ω)) ∧
      (∀ i, IsRightContinuous (fun t ↦ N i t ω)) ∧
      ∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) :
    IdentDistrib (fun ω ↦ (H ω, future N (ci s ω) ω))
      (fun ω ↦ (H ω, paddedReactionDrivers hs (obs (H ω), pad ω))) P P := by
  let f (p : E × (ι → ℝ≥0 → ℕ)) := paddedReactionDrivers hs (obs p.1, p.2)
  have hf : Measurable f := (measurable_paddedReactionDrivers hs).comp
    ((ho.comp measurable_fst).prodMk measurable_snd)
  have hLawH : HasLaw H (P.map H) P := hasLaw_map hH
  have hPair := (hInd.hasLaw_prod hLawH hV).identDistrib (hIndPad.hasLaw_prod hLawH hPad)
  have hfLaw := hPair.comp (measurable_fst.prodMk hf)
  refine (IdentDistrib.of_ae_eq hfLaw.aemeasurable_fst ?_).symm.trans hfLaw
  filter_upwards [h, hObs] with ω hw he
  have hc (t : ℝ≥0) : ci t ω = fun i ↦ intensityClock (r i ∘ X ω) 0 t := funext (hci t ω)
  dsimp only [Function.comp_apply] at he
  exact congrArg (fun v ↦ (H ω, v)) (by
    simpa only [f, he, hc] using paddedReactionDrivers_eq_future hs N I X r ω hw.1 hw.2.1 hw.2.2)

-- The history at the left boundary, extracted from the history at the right boundary.
def restrictReactionHistory {ι : Type*} {d : ℕ} {s T : ℝ≥0} (hs : s ≤ T)
    (h : (Fin d → ℤ) × (Iic T → ReactionReadings ι d)) :
    (Fin d → ℤ) × (Iic s → ReactionReadings ι d) :=
  (h.1, fun t ↦ h.2 ⟨t.val, t.2.trans hs⟩)

lemma measurable_restrictReactionHistory {ι : Type*} {d : ℕ} {s T : ℝ≥0} (hs : s ≤ T) :
    Measurable (restrictReactionHistory (ι := ι) (d := d) hs) :=
  measurable_fst.prodMk (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)

-- Fresh law of a padded block conditional on the observed past. If independent tails are
-- substituted at the right boundary of a physical cell, the resulting block has the original full
-- Poisson driver law and is independent of the history at the left boundary. Its counts through
-- the cell's clock increments are the original counts.
--
-- Source: derived here from the two reaction clock restart laws and independent tail replacement.
theorem hasLaw_indepFun_paddedReactionDrivers {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {s T : ℝ≥0} (hs : s ≤ T) (N : ι → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ)
    (X : Ω → ℝ≥0 → Fin d → ℝ) (r : ι → (Fin d → ℝ) → ℝ≥0)
    {pad : Ω → ι → ℝ≥0 → ℕ} {μ : Measure (ι → ℝ≥0 → ℕ)}
    (hH : Measurable (observedReactionHistory N I X r T))
    (hPad : HasLaw pad μ P)
    (hIndPad : IndepFun (observedReactionHistory N I X r T) pad P)
    (hStartEnd : ∀ U ∈ ({s, T} : Set ℝ≥0),
      let V (ω : Ω) := future N (fun i ↦ intensityClock (r i ∘ X ω) 0 U) ω
      HasLaw V μ P ∧ IndepFun (observedReactionHistory N I X r U) V P)
    (h : ∀ᵐ ω ∂P, (∀ i, Monotone (fun t ↦ N i t ω)) ∧
      (∀ i, IsRightContinuous (fun t ↦ N i t ω)) ∧
      ∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) :
    let V (ω : Ω) := paddedReactionDrivers hs (observedReactionHistory N I X r T ω, pad ω)
    HasLaw V μ P ∧ IndepFun (observedReactionHistory N I X r s) V P := by
  intro V
  have hleft := hStartEnd s (by simp)
  have hright := hStartEnd T (by simp)
  have hObs : id ∘ observedReactionHistory N I X r T =ᵐ[P] observedReactionHistory N I X r T :=
    Filter.EventuallyEq.rfl
  have hh := identDistrib_paddedReactionDrivers hs N I X r hH.aemeasurable id measurable_id hObs
    (fun U ω i ↦ intensityClock (r i ∘ X ω) 0 U) (fun _ _ _ ↦ rfl)
    hright.1 hPad hright.2 hIndPad h
  have hR : Measurable (fun p : ((Fin d → ℤ) × (Iic T → ReactionReadings ι d)) ×
      (ι → ℝ≥0 → ℕ) ↦ (restrictReactionHistory hs p.1, p.2)) :=
    ((measurable_restrictReactionHistory hs).comp measurable_fst).prodMk measurable_snd
  exact ⟨(hh.comp measurable_snd).hasLaw hleft.1,
    indepFun_of_identDistrib_pair hleft.2 (hh.comp hR)⟩

end ProbabilityTheory.ReactionTimeChange
