/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.SetwiseMonotoneMeasures
import Mathlib.MeasureTheory.Measure.Dirac.Basic
open MeasureTheory Set Filter
open scoped Topology ENNReal

-- An uncountable directed family of multiples of a point mass attains infinite mass at its point.
example : (⨆ c : ℝ≥0∞, c • Measure.dirac (0 : ℕ)) ({0} : Set ℕ) = ∞ := by
  have hd : Directed (· ≤ ·) (fun c : ℝ≥0∞ ↦ c • Measure.dirac (0 : ℕ)) := by
    intro a b
    have hb (c : ℝ≥0∞) : c • Measure.dirac (0 : ℕ) ≤ (⊤ : ℝ≥0∞) • Measure.dirac 0 := by
      intro s
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right le_top bot_le
    exact ⟨⊤, hb a, hb b⟩
  rw [iSup_measure_apply_of_directed hd (measurableSet_singleton _)]
  apply top_unique
  apply le_iSup_of_le (⊤ : ℝ≥0∞)
  simp

-- The first term can be infinite: after it the sequence is a fixed finite point mass.
example : let μ (n : ℕ) : Measure ℕ := if n = 0 then ⊤ else Measure.dirac 0
    (⨅ n, μ n) {0} = 1 := by
  let μ (n : ℕ) : Measure ℕ := if n = 0 then ⊤ else Measure.dirac 0
  have hd : Antitone μ := by
    intro n k hnk
    by_cases hn : n = 0
    · simp [μ, hn]
    · have hk : k ≠ 0 := by omega
      simp [μ, hn, hk]
  have hf : μ 1 univ ≠ ∞ := by simp [μ]
  change (⨅ n, μ n) {0} = 1
  rw [iInf_measure_apply_of_antitone_finite_member hd ⟨1, hf⟩ (measurableSet_singleton _)]
  apply le_antisymm
  · apply iInf_le_of_le 1; simp [μ]
  · apply le_iInf; intro n
    have hle : (Measure.dirac 0 : Measure ℕ) ≤ μ n := by by_cases h : n = 0 <;> simp [μ, h]
    simpa using hle ({0} : Set ℕ)

-- Replacing infima by ordinary setwise limits cannot rescue the counting-tail sequence.
example : ¬∃ ν : Measure ℕ, ∀ s : Set ℕ, Tendsto
    (fun n : ℕ ↦ (Measure.count.restrict (Ici n)) s) atTop (𝓝 (ν s)) := by
  obtain ⟨hd, hno⟩ := not_exists_measure_setwise_inf_counting_tails
  rintro ⟨ν, hv⟩
  refine hno ⟨ν, fun s ↦ tendsto_nhds_unique (hv s) (tendsto_atTop_iInf ?_)⟩
  exact fun i j h ↦ hd h s
