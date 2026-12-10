/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ClonalSubclonalPassengerMutations

/-! # Tests for clonal and subclonal passenger counts -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open Domains.Biology.CancerGenomics.ClonalSubclonalPassengers
open Domains.Biology.CancerGenomics.ClonalSubclonalPassengerMutations
open Set Filter Topology

-- Positive mutation probability and high turnover: construct the solutions, then check their
-- counts, their nonzero absolute difference, and their ratio at one founder.
example : ∃ s c : ℕ → ℝ,
    IsFirstStepSolution (3 / 200) (997 / 1000) (Ioo (1 / 2) 1) s ∧
    IsFirstStepSolution (3 / 200) (997 / 1000) {1} c ∧
    s 1 = 5 ∧ c 1 = 997 / 200 ∧ s 1 - c 1 = 3 / 200 ∧ c 1 / s 1 = 997 / 1000 := by
  have h := expected_clonal_subclonal_passengers (b := 1000) (d := 997) (by norm_num)
    (by norm_num) (3 / 200)
  obtain ⟨-, hs, hc, -, -⟩ := h
  obtain ⟨-, ⟨s, h₁⟩, sv⟩ := hs (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨-, ⟨c, h₂⟩, cv⟩ := hc
  let u : Icc (0 : ℝ) 1 := ⟨3 / 200, by constructor <;> norm_num⟩
  have hh := passengerCounts_at_half (u := u) (by constructor <;> norm_num) h₁ h₂
  refine ⟨s, c, h₁, h₂, ?_, ?_, hh.2.1, hh.2.2 (by norm_num [u])⟩
  · rw [(sv s h₁).2]
    norm_num
  · rw [(cv c h₂).2]
    norm_num

-- With turnover 1/2 and threshold 1/3, omitting the fixation atom would give 5/4 instead
-- of 1 for the subclonal count. Both series start at exponent one.
example : HasSum (fun z : ℕ ↦ (1 / 4 : ℝ) * ((5 / 6) ^ (z + 1) - (1 / 2) ^ (z + 1))) 1 ∧
    HasSum (fun z : ℕ ↦ (1 / 4 : ℝ) * (1 / 2) ^ (z + 1)) (1 / 4) := by
  have hd : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have ha : (1 / 3 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hs := hasSum_subclonal (1 / 4) hd ha
  have hc := hasSum_clonal (1 / 4) hd
  norm_num at hs hc ⊢
  exact ⟨hs, hc⟩

-- The half-threshold comparison includes the no-death endpoint. Starting with one cell, a
-- strictly positive passenger probability need not give any clonal passengers.
example : ∃ s c : ℕ → ℝ,
    IsFirstStepSolution (1 / 10) 0 (Ioo (1 / 2) 1) s ∧ IsFirstStepSolution (1 / 10) 0 {1} c ∧
    s 1 = 1 / 10 ∧ c 1 = 0 := by
  have h := expected_clonal_subclonal_passengers (b := 1) (d := 0) le_rfl zero_lt_one (1 / 10)
  simp only [zero_div] at h
  obtain ⟨s, hs⟩ := (h.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2.1
  obtain ⟨c, hc⟩ := h.2.2.1.2.1
  have hh := passengerCounts_at_half (u := ⟨1 / 10, by constructor <;> norm_num⟩)
    ⟨le_rfl, zero_lt_one⟩ hs hc
  refine ⟨s, c, hs, hc, ?_, ?_⟩
  · simpa [hh.1] using hh.2.1
  · simpa using hh.1

-- A diploid allele-frequency window (1/8, 1/4) corresponds to cell fractions (1/4, 1/2),
-- not (1/8, 1/4). The existing series and the first-step solution give the same count.
example : (HasSum (fun z : ℕ ↦ (3 / 200 : ℝ) *
      ((1 - 2 * (1 / 8) * (1 - 997 / 1000)) ^ (z + 1) -
        (1 - 2 * (1 / 4) * (1 - 997 / 1000)) ^ (z + 1))) 10) ∧
    ∃ m : ℕ → ℝ, IsFirstStepSolution (3 / 200) (997 / 1000)
      {x | x / 2 ∈ Ioo (1 / 8) (1 / 4)} m ∧ m 1 = 10 ∧ 2 * m 1 / (1 / (1 / 8) - 4) = 5 := by
  have hd : (997 / 1000 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hf : (1 / 8 : ℝ) ∈ Ioo 0 (1 / 4) := ⟨by norm_num, by norm_num⟩
  constructor
  · convert hasSum_alleleFrequency (3 / 200) hd hf.1 hf.2 (by norm_num) using 1
    norm_num
  · have h := expected_clonal_subclonal_passengers (b := 1000) (d := 997) (by norm_num)
      (by norm_num) (3 / 200)
    obtain ⟨⟨m, hm⟩, hv⟩ := h.2.2.2.1 (1 / 8) hf
    have hr := alleleWindow_recovers_passengerRatio (u := ⟨3 / 200, by constructor <;> norm_num⟩)
      hd hf hm
    refine ⟨m, hm, ?_, hr.trans (by norm_num)⟩
    rw [hv m hm]
    norm_num

-- Both first-step solution families exist on the entire physical parameter range, not
-- just at a few sampled turnover values. Hence the left-hand limit is non-vacuous.
example : ∃ s c : ℝ → ℕ → ℝ,
    (∀ δ ∈ Ico (0 : ℝ) 1, IsFirstStepSolution (1 / 10) δ (Ioo (1 / 2) 1) (s δ)) ∧
    (∀ δ ∈ Ico (0 : ℝ) 1, IsFirstStepSolution (1 / 10) δ {1} (c δ)) ∧
    Tendsto (fun δ ↦ c δ 1 / s δ 1) (𝓝[<] 1) (𝓝 1) := by
  classical
  have hex (δ : ℝ) : ∃ s c : ℕ → ℝ, δ ∈ Ico 0 1 →
      IsFirstStepSolution (1 / 10) δ (Ioo (1 / 2) 1) s ∧ IsFirstStepSolution (1 / 10) δ {1} c := by
    by_cases hd : δ ∈ Ico 0 1
    · have h := expected_clonal_subclonal_passengers (b := 1) hd.1 hd.2 (1 / 10)
      simp only [div_one] at h
      obtain ⟨s, hs⟩ := (h.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2.1
      obtain ⟨c, hc⟩ := h.2.2.1.2.1
      exact ⟨s, c, fun _ ↦ ⟨hs, hc⟩⟩
    · exact ⟨0, 0, fun h ↦ (hd h).elim⟩
  choose s c h using hex
  have hs := fun δ hd ↦ (h δ hd).1
  have hc := fun δ hd ↦ (h δ hd).2
  exact ⟨s, c, hs, hc, tendsto_clonal_div_subclonal_at_half
    ⟨1 / 10, by constructor <;> norm_num⟩ hs hc⟩
