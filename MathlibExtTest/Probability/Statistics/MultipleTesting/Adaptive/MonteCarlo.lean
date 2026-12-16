/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.MonteCarlo

/-! # Tests for adaptive Monte Carlo multiple testing -/

open WantedExt.Biology.AdaptiveMonteCarloMultipleTestingWanted
open MathlibExt.Probability.Statistics.MultipleTesting
open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.Adaptive.MonteCarlo

-- The first entry is positive only after swapping. Exhaustion gives the same add-one p-value.
example (bounds : ConfidenceBounds 1) :
    let B : SamplePool 1 2 := fun _ j => decide (j = 1)
    let σ : RevealOrder 1 2 := fun _ => Equiv.swap 0 1
    observedCount B σ 0 1 = 1 ∧ observedCount B (fun _ => 1) 0 1 = 0 ∧
      interval 2 bounds B σ 0 1 = (2 / 3, 2 / 3) := by
  simp only [interval, observedCount, Fin.sum_univ_two]
  norm_num [sampleCount, Finset.sum_range_succ, Equiv.swap_apply_def]

-- When rank falls from two to one, the first interval straddles the new cutoff.
-- Only that row needs a second batch, and its exhausted p-value is exactly on the cutoff.
private def pool : SamplePool 2 3 := fun i _ => decide (i = 1)
private noncomputable def limits : ConfidenceBounds 2 := fun i _ _ =>
  if i = 0 then (0, 1 / 2) else (1, 1)

example (σ : RevealOrder 2 3) :
    let step := amtStep (1 / 2) 2 2 limits pool σ
    let start : AMTState 2 := ⟨fun _ => 0, 2⟩
    (step start).rank = 1 ∧ (step (step start)).stage 0 = 2 ∧
      (step (step start)).stage 1 = 1 ∧ amtRejections (1 / 2) 2 2 limits pool σ = {0} := by
  classical
  let F := amtStep (1 / 2) 2 2 limits pool σ
  let s₀ : AMTState 2 := ⟨fun _ => 0, 2⟩
  let s₁ : AMTState 2 := ⟨fun _ => 1, 1⟩
  let s₂ : AMTState 2 := ⟨fun i => if i = 0 then 2 else 1, 1⟩
  have count₂ (p : Fin 2 → ℝ) (t : ℝ) : numBelow p t =
      (if p 0 ≤ t then 1 else 0) + (if p 1 ≤ t then 1 else 0) := by
    simp only [numBelow, Finset.card_filter, Fin.sum_univ_two]
  have I₀ (i) : interval 2 limits pool σ i 0 = (0, 1) := by simp [interval, sampleCount]
  have I₁ (i) : interval 2 limits pool σ i 1 = if i = 0 then (0, 1 / 2) else (1, 1) := by
    norm_num [interval, sampleCount, Finset.sum_range_succ, limits]
  have I₂ : interval 2 limits pool σ 0 2 = (1 / 4, 1 / 4) := by
    norm_num [interval, sampleCount, Finset.sum_range_succ, observedCount, pool]
  have U₀ : uncertain (1 / 2) (stateBounds 2 limits pool σ s₀) s₀.rank = Finset.univ := by
    ext i
    norm_num [uncertain, stateBounds, s₀, I₀]
  have h01 : F s₀ = s₁ := by
    simp only [F, amtStep, U₀, Finset.univ_nonempty.ne_empty, ite_false, Finset.mem_univ,
      ite_true, s₀, s₁]
    norm_num [lowerRank, Function.iterate_succ_apply, count₂, I₁]
  have U₁ : uncertain (1 / 2) (stateBounds 2 limits pool σ s₁) s₁.rank = {0} := by
    ext i
    fin_cases i <;> norm_num [uncertain, stateBounds, s₁, I₁]
  have h12 : F s₁ = s₂ := by
    simp only [F, amtStep, U₁, Finset.singleton_ne_empty, ite_false, Finset.mem_singleton,
      s₁, s₂]
    norm_num [lowerRank, Function.iterate_succ_apply, count₂, I₁, I₂]
  have U₂ : uncertain (1 / 2) (stateBounds 2 limits pool σ s₂) s₂.rank = ∅ := by
    ext i
    fin_cases i <;> norm_num [uncertain, stateBounds, s₂, I₁, I₂]
  have h22 : F s₂ = s₂ := ite_eq_left U₂
  have hfinal : amtFinalState (1 / 2) 2 2 limits pool σ = s₂ := by
    change F^[3] (F (F s₀)) = s₂
    rw [h01, h12, Function.iterate_fixed h22]
  change (F s₀).rank = 1 ∧ (F (F s₀)).stage 0 = 2 ∧ (F (F s₀)).stage 1 = 1 ∧ _
  rw [h01, h12]
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext i
  fin_cases i <;> norm_num [amtRejections, hfinal, s₂, stateBounds, I₁, I₂]

-- Non-vacuity of the conditional guarantee: the one-entry pool is exhausted at batch one,
-- so neither confidence tail can fail, under any pool law or on any positive-mass fiber.
private def unitBounds : ConfidenceBounds 1 := fun _ _ _ => (0, 1)

example (ν : Measure (SamplePool 1 1)) [IsProbabilityMeasure ν] (p : Fin 1 → ℝ)
    (hp : ν {B | fullMonteCarloPValue B = p} ≠ 0) :
    9 / 10 ≤ ((ν.prod (revealLaw 1 1))[|{x | fullMonteCarloPValue x.1 = p}]).real
      {x | amtRejections (1 / 2) 2 1 unitBounds x.1 x.2 = bhRejections (1 / 2) p} := by
  have he (B : SamplePool 1 1) (σ : RevealOrder 1 1) (i : Fin 1) :
      interval 2 unitBounds B σ i 1 = (fullMonteCarloPValue B i, fullMonteCarloPValue B i) := by
    have hσ : σ i 0 = 0 := Subsingleton.elim _ _
    simp only [interval, fullMonteCarloPValue, observedCount, Fin.sum_univ_one, hσ]
    cases h : B i 0 <;> norm_num [sampleCount, Finset.sum_range_succ]
  have hrec := amt_recovers_fullMonteCarlo_bh 1 1 (by decide) (by decide) (1 / 2) 2 (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by decide) (by omega)
    (by norm_num [sampleCount, Finset.sum_range_succ]) unitBounds (by simp [unitBounds])
    (by
      intro B i l h₁ hl
      obtain rfl : l = 1 := by omega
      norm_num [he])
    (by
      intro B i l h₁ hl
      obtain rfl : l = 1 := by omega
      norm_num [he])
  convert hrec.2.2.2.1 ν inferInstance p hp using 1
  norm_num

end MathlibExtTest.Probability.Statistics.MultipleTesting.Adaptive.MonteCarlo
