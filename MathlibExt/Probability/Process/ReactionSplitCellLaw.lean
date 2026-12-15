/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionSplitJoint
public import MathlibExt.Probability.Process.ReactionPaddedDrivers
public import MathlibExt.Probability.Process.IndependentProductNoise

/-! # Padding one split-coupling cell on a product probability space -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonStoppingLine

-- Retain the split counts consumed on the cell and fill the unused tails from the separate
-- sample, keeping the original split process on the first sample.
noncomputable def paddedSplitCell {Ω : Type*} {d R : ℕ} {s T : ℝ≥0} (hs : s ≤ T)
    (N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X Z : Ω → ReactionPath d)
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (pair : Ω × Ω) : Fin 3 × Fin R → ℝ≥0 → ℕ :=
  let J (ω : Ω) := jointState (I ω) (I ω)
  let W (ω : Ω) (t : ℝ≥0) := jointState (X ω t) (Z ω t)
  paddedReactionDrivers hs
    (observedReactionHistory N J W (jointSplitRate r r') T pair.1, fun i t ↦ N i t pair.2)

end ProbabilityTheory.ReactionTimeChange

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange

open ProbabilityTheory PoissonStoppingLine

-- Law of a padded split cell on independent samples. Its block has the full joint split-driver
-- law and is independent of the original initial state, state history, and stopped count and
-- clock observations through the left endpoint.
--
-- Source: derived here by using the second sample as independent replacement tails.
theorem IsSplitCoupling.hasLaw_paddedSplitCell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hn : ∀ i t, Measurable (N i t)) (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k))
    {s T : ℝ≥0} (hs : s ≤ T) :
    let J (ω : Ω) := jointState (I ω) (I ω)
    let W (ω : Ω) (t : ℝ≥0) := jointState (X ω t) (Z ω t)
    let H (ω : Ω × Ω) := observedReactionHistory N J W (jointSplitRate r r') s ω.1
    let V := paddedSplitCell hs N I X Z r r'
    Measurable V ∧ HasLaw V (driversLaw P N) (P.prod P) ∧ IndepFun H V (P.prod P) := by
  intro J W H V
  let rate := jointSplitRate r r'
  have hx : Measurable (Function.uncurry W) := measurable_jointReactionEval h.2.1 h.2.2.1
  have hi : Measurable J := measurable_jointState h.1 h.1
  have hR := measurable_jointSplitRate hr hr'
  have hHist (U : ℝ≥0) : Measurable (observedReactionHistory N J W rate U) :=
    measurable_observedReactionHistory hn hi hx hR U
  let pad (ω : Ω) (i : Fin 3 × Fin R) (t : ℝ≥0) := N i t ω
  have hpad : Measurable pad := Measurable.of_eval fun i ↦ Measurable.of_eval (hn i)
  have hPadLaw : HasLaw pad (driversLaw P N) P :=
    h.2.2.2.1.2.2.hasLaw_pi (fun i ↦ hasLaw_map (Measurable.of_eval (hn i)).aemeasurable)
  have hp := (measurePreserving_fst (μ := P) (ν := P))
  have hq := (measurePreserving_snd (μ := P) (ν := P))
  let N' (i : Fin 3 × Fin R) (t : ℝ≥0) (ω : Ω × Ω) := N i t ω.1
  let J' := J ∘ (Prod.fst : Ω × Ω → Ω)
  let W' := W ∘ (Prod.fst : Ω × Ω → Ω)
  let pad' := pad ∘ (Prod.snd : Ω × Ω → Ω)
  have hHist' (U : ℝ≥0) : Measurable (observedReactionHistory N' J' W' rate U) :=
    (hHist U).comp measurable_fst
  have hIndPad : IndepFun (observedReactionHistory N' J' W' rate T) pad' (P.prod P) :=
    indepFun_prod (hHist T) hpad
  have hEndpoint (U : ℝ≥0) :
      let V' (ω : Ω × Ω) := future N' (fun i ↦ intensityClock (rate i ∘ W' ω) 0 U) ω
      HasLaw V' (driversLaw P N) (P.prod P) ∧
        IndepFun (observedReactionHistory N' J' W' rate U) V' (P.prod P) := by
    have hh := h.hasLaw_restart hn hr hr' U
    exact ⟨hh.1.comp hp.hasLaw, hh.2.comp_of_hasLaw (hHist U).aemeasurable
      hh.1.aemeasurable hp.hasLaw⟩
  have hm : ∀ᵐ ω ∂P, ∀ i, Monotone (fun t ↦ N i t ω) :=
    ae_all_iff.mpr fun i ↦ (h.2.2.2.1.1 i).ae_monotone
  have hright : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω) :=
    ae_all_iff.mpr fun i ↦ (h.2.2.2.1.2.1 i).mono fun _ hw ↦ hw.isRightContinuous
  have ho : ∀ᵐ ω ∂P, (∀ i, Monotone (fun t ↦ N i t ω)) ∧
      (∀ i, IsRightContinuous (fun t ↦ N i t ω)) ∧
      ∀ i, IntegrableOn (fun t : ℝ ↦ (rate i (W ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)) := by
    filter_upwards [hm, hright, h.ae_jointTimeChange hr hr'] with ω hmω hRω hPath
    exact ⟨hmω, hRω, hPath.2.1 T⟩
  have hgood : ∀ᵐ ω ∂P.prod P,
      (∀ i, Monotone (fun t ↦ N' i t ω)) ∧
      (∀ i, IsRightContinuous (fun t ↦ N' i t ω)) ∧
      ∀ i, IntegrableOn (fun t : ℝ ↦ (rate i (W' ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)) :=
    hp.quasiMeasurePreserving.ae ho
  have hBlock := hasLaw_indepFun_paddedReactionDrivers hs N' J' W' rate
    (hHist' T) (hPadLaw.comp hq.hasLaw) hIndPad (fun U _ ↦ hEndpoint U) hgood
  exact ⟨(measurable_paddedReactionDrivers hs).comp ((hHist' T).prodMk
    (hpad.comp measurable_snd)), hBlock.1, hBlock.2⟩

end WantedExt.Biology.LocalCommonReactionPathWanted
