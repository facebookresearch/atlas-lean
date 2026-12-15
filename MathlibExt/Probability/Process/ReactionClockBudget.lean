/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionTimeChangeUniqueness

/-! # Deterministic observability of a rectangular clock budget -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

-- Rectangle determinacy for integer time changes. Consider two reaction paths satisfying the same
-- time-change equations, with the same integer initial state, integer jumps and rates. Suppose
-- that their counting drivers agree up to specified operational bounds, one per driver. If one
-- path's clock readings stay within those bounds through the given physical horizon, the paths
-- agree throughout that horizon; in particular the other path reaches the same clock readings.
--
-- Source: derived here by using the common drivers below the rectangle and pathwise uniqueness.
theorem reaction_paths_agree_within_clock_budget {ι : Type*} [Fintype ι] {d : ℕ}
    (X Y : ℝ≥0 → Fin d → ℝ) (x₀ : Fin d → ℤ) (T : ℝ≥0) (N M : ι → ℝ≥0 → ℕ)
    (rate : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (u : ι → ℝ≥0)
    (hRX : IsRightContinuous X) (hRY : IsRightContinuous Y)
    (hI : ∀ i, IntegrableOn (fun t : ℝ ↦ (rate i (X t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hNm : ∀ i, EqOn (N i) (M i) (Iic (u i)))
    (hX : ∀ t ∈ Icc 0 T, X t = integerVector d x₀ +
      ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • integerVector d (ζ i))
    (hY : ∀ t ∈ Icc 0 T, Y t = integerVector d x₀ +
      ∑ i, M i (intensityClock (rate i ∘ Y) 0 t) • integerVector d (ζ i))
    (hbound : ∀ i, intensityClock (rate i ∘ X) 0 T ≤ u i) :
    EqOn X Y (Icc 0 T) := by
  refine reaction_time_change_eqOn_integer X Y x₀ T M rate ζ hRX hRY ?_ hY
  intro t ht
  have he (i : ι) : N i (intensityClock (rate i ∘ X) 0 t) =
      M i (intensityClock (rate i ∘ X) 0 t) := by
    apply hNm i
    exact ((monotoneOn_intensityClock (hI i)) ht ⟨zero_le, le_rfl⟩ ht.2).trans (hbound i)
  rw [hX t ht]
  simp only [he]

-- A reaction clock budget depends only on the stopped drivers. Two right-continuous integer
-- reaction paths with common rates and initial state, whose drivers agree up to a vector of
-- operational bounds, either both respect that budget at the physical horizon or both exceed it.
-- This uses integrability of the reaction rates along both paths on the horizon.
--
-- Source: derived here by applying rectangle determinacy in both directions.
theorem reaction_clock_budget_iff {ι : Type*} [Fintype ι] {d : ℕ}
    (X Y : ℝ≥0 → Fin d → ℝ) (x₀ : Fin d → ℤ) (T : ℝ≥0) (N M : ι → ℝ≥0 → ℕ)
    (rate : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ) (u : ι → ℝ≥0)
    (hRX : IsRightContinuous X) (hRY : IsRightContinuous Y)
    (hIX : ∀ i, IntegrableOn (fun t : ℝ ↦ (rate i (X t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hIY : ∀ i, IntegrableOn (fun t : ℝ ↦ (rate i (Y t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hNm : ∀ i, EqOn (N i) (M i) (Iic (u i)))
    (hX : ∀ t ∈ Icc 0 T, X t = integerVector d x₀ +
      ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • integerVector d (ζ i))
    (hY : ∀ t ∈ Icc 0 T, Y t = integerVector d x₀ +
      ∑ i, M i (intensityClock (rate i ∘ Y) 0 t) • integerVector d (ζ i)) :
    (∀ i, intensityClock (rate i ∘ X) 0 T ≤ u i) ↔
      (∀ i, intensityClock (rate i ∘ Y) 0 T ≤ u i) := by
  have he (i : ι) (h : EqOn X Y (Icc 0 T)) :
      intensityClock (rate i ∘ X) 0 T = intensityClock (rate i ∘ Y) 0 T :=
    intensityClock_congr_Ioo zero_le (fun t ht ↦ congrArg (rate i) (h ⟨ht.1.le, ht.2.le⟩))
  constructor
  · intro h i
    rw [← he i (reaction_paths_agree_within_clock_budget X Y x₀ T N M rate ζ u
      hRX hRY hIX hNm hX hY h)]
    exact h i
  · intro h i
    rw [he i (reaction_paths_agree_within_clock_budget Y X x₀ T M N rate ζ u
      hRY hRX hIY (fun i ↦ (hNm i).symm) hY hX h).symm]
    exact h i

end ProbabilityTheory.ReactionTimeChange
