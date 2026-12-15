/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionCouplingModel
public import MathlibExt.Probability.Process.PoissonMeasurableVersion

/-! # Measurable versions preserve the exact reaction coupling equations -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.LocalCommonReactionPathWanted

/-- **A measurable version of a unit Poisson driver array.** The whole array agrees on one
full-measure event, so random operational times may also be substituted.

Source: derived here by preserving the càdlàg property under whole-path equality. -/
theorem IsUnitPoissonFamily.exists_measurable_version {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} {N : ι → ℝ≥0 → Ω → ℕ}
    (h : IsUnitPoissonFamily P N) :
    ∃ M, (∀ i t, Measurable (M i t)) ∧ IsUnitPoissonFamily P M ∧
      ∀ᵐ ω ∂P, ∀ i t, M i t ω = N i t ω := by
  obtain ⟨M, hm, hM, hi, he⟩ := exists_measurable_poisson_family_version h.1
    (fun i ↦ (h.2.1 i).mono fun _ hp ↦ hp.isRightContinuous) h.2.2
  refine ⟨M, hm, ⟨hM, fun i ↦ ?_, hi⟩, he⟩
  filter_upwards [he, h.2.1 i] with ω hω hc
  exact (funext (hω i)).symm ▸ hc

/-- **Replacing the split drivers leaves the same coupling.**

Source: derived here by substituting the almost surely identical drivers in the equations. -/
theorem IsSplitCoupling.exists_measurable_drivers {Ω : Type*} [MeasurableSpace Ω]
    {d R : ℕ} {P : Measure Ω} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N) :
    ∃ M, (∀ i t, Measurable (M i t)) ∧ IsSplitCoupling d R P I ζ r r' X Z M := by
  rcases h with ⟨hI, hX, hZ, hN, hInd, hIX, hIZ, hEq⟩
  obtain ⟨M, hm, hM, he⟩ := hN.exists_measurable_version
  refine ⟨M, hm, hI, hX, hZ, hM, hInd.congr .rfl ?_, hIX, hIZ, ?_⟩
  · filter_upwards [he] with ω hw
    funext i t
    exact (hw i t).symm
  · filter_upwards [he, hEq] with ω hw hEq
    intro t j
    simpa only [hw] using hEq t j

/-- **Replacing the local drivers leaves the same coupling.**

Source: derived here by substituting the almost surely identical drivers in the cell equations. -/
theorem IsLocalCRPCoupling.exists_measurable_drivers {Ω : Type*} [MeasurableSpace Ω]
    {d R : ℕ} {P : Measure Ω} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin R × ℕ → ℝ≥0 → Ω → ℕ} (h : IsLocalCRPCoupling d R P I ζ r r' s X Z N) :
    ∃ M, (∀ i t, Measurable (M i t)) ∧ IsLocalCRPCoupling d R P I ζ r r' s X Z M := by
  rcases h with ⟨hI, hX, hZ, hN, hInd, hIX, hIZ, hEq⟩
  obtain ⟨M, hm, hM, he⟩ := hN.exists_measurable_version
  refine ⟨M, hm, hI, hX, hZ, hM, hInd.congr .rfl ?_, hIX, hIZ, ?_⟩
  · filter_upwards [he] with ω hw
    funext i t
    exact (hw i t).symm
  · filter_upwards [he, hEq] with ω hw hEq
    exact ⟨hEq.1, fun m t ht j ↦ by simpa only [hw] using hEq.2 m t ht j⟩

end WantedExt.Biology.LocalCommonReactionPathWanted
