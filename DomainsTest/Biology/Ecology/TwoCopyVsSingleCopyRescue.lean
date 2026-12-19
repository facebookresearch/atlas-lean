/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.TwoCopyVsSingleCopyRescue

/-!
# Tests for Domains.Biology.Ecology.TwoCopyVsSingleCopyRescue

Concrete instances with wild-type rates `(1, 2)`, `Nbar = 100` and `u = 1 / 10`. Without
dosage, homozygotes have rates `(2, 1)`; with dosage, one mutant copy gives `(2, 1)`.
-/

namespace DomainsTest.Biology.Ecology.TwoCopyVsSingleCopyRescue

open MeasureTheory Set WantedExt.Biology
open WantedExt.Biology.TwoCopyVsSingleCopyRescueWanted
open MulticopyPlasmidEstablishmentWanted DeNovoEvolutionaryRescueWanted
open scoped NNReal

/-- Division rates of a one-copy cell: wild type `1`, mutant `2`. -/
noncomputable def birthOne (i : ℕ) : ℝ := if i = 0 then 1 else 2

/-- Death rates: wild type `2`, any mutant `1`. -/
noncomputable def deathAll (i : ℕ) : ℝ := if i = 0 then 2 else 1

/-- Division rates of a two-copy cell: wild type `1`, one mutant copy `l1`, two `l2`. -/
noncomputable def birthTwo (l1 l2 : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i = 1 then l1 else l2

lemma birthOne_nonneg : ∀ i ≤ 1, 0 ≤ birthOne i := by
  intro i _
  unfold birthOne
  split_ifs <;> norm_num

lemma deathAll_nonneg (k : ℕ) : ∀ i ≤ k, 0 ≤ deathAll i := by
  intro i _
  unfold deathAll
  split_ifs <;> norm_num

lemma birthTwo_nonneg {l1 l2 : ℝ} (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) :
    ∀ i ≤ 2, 0 ≤ birthTwo l1 l2 i := by
  intro i _
  unfold birthTwo
  split_ifs <;> linarith

/-- No dosage effect with heterozygote rates `(lambdaHet, 1)`, at the concrete parameters. -/
lemma noDosage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {lambdaHet : ℝ} (hl : 0 < lambdaHet) (p : ℕ → ℝ) (C₁ C₂ : ℝ≥0 → Ω → ℕ)
    (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo lambdaHet 2) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    (establishmentProb 1 birthOne deathAll > establishmentProb 2 (birthTwo lambdaHet 2) deathAll ↔
        1 / lambdaHet > 2 / 3 * (1 / 2)) ∧
      (lambdaHet / 1 ≤ 2 / 1 →
        establishmentProb 1 birthOne deathAll >
          establishmentProb 2 (birthTwo lambdaHet 2) deathAll) ∧
      (rescueProbability P C₂ > rescueProbability P C₁ ↔
        lambdaHet / 1 > 3 * (2 / 1) / (1 + 2 * (2 / 1))) ∧
      (∀ s α : ℝ, (1 : ℝ) = 1 → (1 : ℝ) = 1 → (2 : ℝ) = 1 + s → lambdaHet = 1 + α * s →
        (rescueProbability P C₂ > rescueProbability P C₁ ↔ 1 / (3 + 2 * s) < α)) :=
  (two_copy_vs_single_copy_rescue P 100 1 2 (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 2 1 lambdaHet 1 birthOne deathAll (birthTwo lambdaHet 2)
    deathAll p C₁ C₂ (by norm_num) (by norm_num) (by norm_num) hl birthOne_nonneg
    (deathAll_nonneg 1) (birthTwo_nonneg hl.le (by norm_num)) (deathAll_nonneg 2)
    (by simp [birthOne]) (by simp [deathAll]) (by simp [birthOne]) (by simp [deathAll])
    (by simp [birthTwo]) (by simp [deathAll]) (by simp [birthTwo]) (by simp [deathAll])
    (by simp [birthTwo]) (by simp [deathAll]) hp1 hp2 hp1I hp2I hC₁ hC₂

/-- Dosage effect with two-mutant-copy rates `(lambda2, 1)`, at the concrete parameters. -/
lemma dosage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {lambda2 : ℝ} (hl : 2 ≤ lambda2) (q : ℕ → ℝ) (D₁ D₂ : ℝ≥0 → Ω → ℕ)
    (hq1 : q 1 = establishmentProb 1 birthOne deathAll)
    (hq2 : q 2 = establishmentProb 2 (birthTwo 2 lambda2) deathAll)
    (hq1I : q 1 ∈ Icc 0 1) (hq2I : q 2 ∈ Icc 0 1)
    (hD₁ : IsRescueProcess P D₁ 100 1 2 (1 / 10 * 1) (q 1))
    (hD₂ : IsRescueProcess P D₂ 100 1 2 (1 / 10 * 2) (q 2)) :
    (establishmentProb 2 (birthTwo 2 lambda2) deathAll > establishmentProb 1 birthOne deathAll ↔
        lambda2 / 1 > (2 / 1) ^ 2) ∧
      rescueProbability P D₂ > rescueProbability P D₁ :=
  (two_copy_vs_single_copy_rescue P 100 1 2 (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 2 1 lambda2 1 birthOne deathAll (birthTwo 2 lambda2)
    deathAll q D₁ D₂ (by norm_num) (by norm_num) (by norm_num) hl le_rfl birthOne_nonneg
    (deathAll_nonneg 1) (birthTwo_nonneg (by norm_num) (by linarith)) (deathAll_nonneg 2)
    (by simp [birthOne]) (by simp [deathAll]) (by simp [birthOne]) (by simp [deathAll])
    (by simp [birthTwo]) (by simp [deathAll]) (by simp [birthTwo]) (by simp [deathAll])
    (by simp [birthTwo]) (by simp [deathAll]) hq1 hq2 hq1I hq2I hD₁ hD₂

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (p : ℕ → ℝ) (C₁ C₂ : ℝ≥0 → Ω → ℕ)

/-- A heterozygote with rates `(3/2, 1)`: one copy establishes better (both the ratio criterion
and the general criterion), yet two copies rescue better since `3/2 > 6/5`. -/
example (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo (3 / 2) 2) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    establishmentProb 1 birthOne deathAll > establishmentProb 2 (birthTwo (3 / 2) 2) deathAll ∧
      rescueProbability P C₂ > rescueProbability P C₁ := by
  obtain ⟨ha, -, hc, -⟩ := noDosage P (by norm_num) p C₁ C₂ hp1 hp2 hp1I hp2I hC₁ hC₂
  exact ⟨ha.2 (by norm_num), hc.2 (by norm_num)⟩

/-- The ratio criterion alone also gives the one-copy advantage in establishment. -/
example (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo (3 / 2) 2) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    establishmentProb 1 birthOne deathAll > establishmentProb 2 (birthTwo (3 / 2) 2) deathAll :=
  (noDosage P (by norm_num) p C₁ C₂ hp1 hp2 hp1I hp2I hC₁ hC₂).2.1 (by norm_num)

/-- A heterozygote with rates `(4, 1)`, fitter than homozygotes: since `1/4 < 1/3`, one copy no
longer establishes better, and two copies rescue better. -/
example (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo 4 2) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    ¬ establishmentProb 1 birthOne deathAll > establishmentProb 2 (birthTwo 4 2) deathAll ∧
      rescueProbability P C₂ > rescueProbability P C₁ := by
  obtain ⟨ha, -, hc, -⟩ := noDosage P (by norm_num) p C₁ C₂ hp1 hp2 hp1I hp2I hC₁ hC₂
  exact ⟨fun h => absurd (ha.1 h) (by norm_num), hc.2 (by norm_num)⟩

/-- The selection-coefficient form with `s = 1`, `α = 1/2` (heterozygote rates `(3/2, 1)`):
`1/5 < 1/2`, so two copies rescue better. -/
example (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo (3 / 2) 2) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    rescueProbability P C₂ > rescueProbability P C₁ := by
  obtain ⟨-, -, -, hd⟩ := noDosage P (by norm_num) p C₁ C₂ hp1 hp2 hp1I hp2I hC₁ hC₂
  exact (hd 1 (1 / 2) rfl rfl (by norm_num) (by norm_num)).2 (by norm_num)

/-- The selection-coefficient form with `s = 1`, `α = 1/10` (heterozygote rates `(11/10, 1)`):
`1/10 < 1/5`, so two copies do not rescue better, while one copy establishes better. -/
example (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo (11 / 10) 2) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    ¬ rescueProbability P C₂ > rescueProbability P C₁ ∧
      establishmentProb 1 birthOne deathAll >
        establishmentProb 2 (birthTwo (11 / 10) 2) deathAll := by
  obtain ⟨-, hb, -, hd⟩ := noDosage P (by norm_num) p C₁ C₂ hp1 hp2 hp1I hp2I hC₁ hC₂
  refine ⟨fun h => ?_, hb (by norm_num)⟩
  have := (hd 1 (1 / 10) rfl rfl (by norm_num) (by norm_num)).1 h
  norm_num at this

/-- Dosage effect with two-copy rates `(5, 1)`: since `5 > 2 ^ 2`, two copies establish better,
and they rescue better. -/
example (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo 2 5) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    establishmentProb 2 (birthTwo 2 5) deathAll > establishmentProb 1 birthOne deathAll ∧
      rescueProbability P C₂ > rescueProbability P C₁ := by
  obtain ⟨he, hr⟩ := dosage P (by norm_num) p C₁ C₂ hp1 hp2 hp1I hp2I hC₁ hC₂
  exact ⟨he.2 (by norm_num), hr⟩

/-- Dosage effect with two-copy rates `(3, 1)`: since `3 < 2 ^ 2`, two copies do not establish
better, yet they still rescue better. -/
example (hp1 : p 1 = establishmentProb 1 birthOne deathAll)
    (hp2 : p 2 = establishmentProb 2 (birthTwo 2 3) deathAll)
    (hp1I : p 1 ∈ Icc 0 1) (hp2I : p 2 ∈ Icc 0 1)
    (hC₁ : IsRescueProcess P C₁ 100 1 2 (1 / 10 * 1) (p 1))
    (hC₂ : IsRescueProcess P C₂ 100 1 2 (1 / 10 * 2) (p 2)) :
    ¬ establishmentProb 2 (birthTwo 2 3) deathAll > establishmentProb 1 birthOne deathAll ∧
      rescueProbability P C₂ > rescueProbability P C₁ := by
  obtain ⟨he, hr⟩ := dosage P (by norm_num) p C₁ C₂ hp1 hp2 hp1I hp2I hC₁ hC₂
  exact ⟨fun h => absurd (he.1 h) (by norm_num), hr⟩

end Examples

end DomainsTest.Biology.Ecology.TwoCopyVsSingleCopyRescue
