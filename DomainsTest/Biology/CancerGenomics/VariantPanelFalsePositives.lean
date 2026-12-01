/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.VariantPanelFalsePositives
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.VariantPanelFalsePositives
open MathlibExt.Biology.CancerGenomics.DetectionPower

private noncomputable def fair : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def fairCoin : Measure (Fin 2) := bernoulliMeasure 1 0 fair

private instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

private noncomputable def fairPanel (n : ℕ) : Measure (Fin n → Fin 2) :=
  Measure.pi (fun _ : Fin n ↦ fairCoin)

private instance (n : ℕ) : IsProbabilityMeasure (fairPanel n) := by
  unfold fairPanel
  infer_instance

private def call {n : ℕ} (i : Fin n) (outcome : Fin n → Fin 2) : ℕ := (outcome i).val

private theorem call_measurable {n : ℕ} (i : Fin n) : Measurable (@call n i) :=
  (Measurable.of_discrete (f := Fin.val)).comp (measurable_pi_apply i)

private theorem call_law {n : ℕ} (i : Fin n) :
    HasLaw (call i) (bernoulliMeasure 1 0 fair) (fairPanel n) := by
  have hmap : HasLaw Fin.val (bernoulliMeasure 1 0 fair) fairCoin := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    rw [fairCoin, map_bernoulliMeasure]
    rfl
  exact hmap.comp (measurePreserving_eval (fun _ : Fin n ↦ fairCoin) i).hasLaw

private theorem independent_calls (n : ℕ) : iIndepFun (@call n) (fairPanel n) :=
  iIndepFun_pi (μ := fun _ : Fin n ↦ fairCoin) (X := fun _ ↦ Fin.val)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)

private theorem fair_singleton (x : Fin 2) : fairCoin.real {x} = 1 / 2 := by
  fin_cases x <;> norm_num [fairCoin, bernoulliMeasure_real_apply, fair]

private theorem fair_pair_mass (w : Fin 2 → Fin 2) : (fairPanel 2).real {w} = 1 / 4 := by
  rw [Measure.real_def, fairPanel, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul]
  change fairCoin.real {w 0} * fairCoin.real {w 1} = _
  rw [fair_singleton, fair_singleton]
  norm_num

-- With a single fair assay, exactly the positive outcome qualifies.
example : (fairPanel 1).real {w | 1 ≤ ∑ i, call i w} = 1 / 2 := by
  have h : {w : Fin 1 → Fin 2 | 1 ≤ ∑ i, call i w} = {![1]} := by
    ext w
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, Set.mem_singleton_iff]
    constructor
    · intro hw
      funext i
      fin_cases i
      apply Fin.ext
      change 1 ≤ (w 0).val at hw
      have hl := (w 0).isLt
      change (w 0).val = 1
      omega
    · rintro rfl
      decide
  rw [h, Measure.real_def, fairPanel, Measure.pi_singleton, Fin.prod_univ_one]
  exact fair_singleton 1

-- For k = 2, the lower endpoint n = k - 1 is the impossible-event case.
example : (fairPanel 1).real {w | 2 ≤ ∑ i, call i w} = 0 := by
  have h : {w : Fin 1 → Fin 2 | 2 ≤ ∑ i, call i w} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, call, Set.mem_empty_iff_false]
    exact iff_false_intro (not_le_of_gt (w 0).isLt)
  rw [h, measureReal_empty]

-- Each ordered pair has mass 1/4. The one-of-two rule rejects only (0,0), and the
-- two-of-two rule accepts only (1,1). In particular raising k decreases the null rate.
private theorem two_assay_rates :
    (fairPanel 2).real {w | 1 ≤ ∑ i, call i w} = 3 / 4 ∧
    (fairPanel 2).real {w | 2 ≤ ∑ i, call i w} = 1 / 4 := by
  have pair (w : Fin 2 → Fin 2) (a b : Fin 2) :
      w = ![a, b] ↔ (w 0).val = a.val ∧ (w 1).val = b.val := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨ha, hb⟩
      funext i
      fin_cases i
      · exact Fin.ext ha
      · exact Fin.ext hb
  have h1 : {w : Fin 2 → Fin 2 | 1 ≤ ∑ i, call i w} = ({![0, 0]} : Set _)ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, pair,
      Fin.sum_univ_two, call]
    omega
  have h2 : {w : Fin 2 → Fin 2 | 2 ≤ ∑ i, call i w} = {![1, 1]} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, pair, Fin.sum_univ_two, call]
    have hl := (w 0).isLt
    have hr := (w 1).isLt
    omega
  rw [h1, h2, probReal_compl_eq_one_sub (measurableSet_singleton _), fair_pair_mass, fair_pair_mass]
  norm_num

-- At fixed k = 1 a single assay with the smaller background rate has a smaller FPR.
example : (bernoulliMeasure (1 : Fin 2) 0 ⟨1 / 4, by constructor <;> norm_num⟩).real {1} <
    fairCoin.real {1} := by
  rw [fair_singleton]
  norm_num [bernoulliMeasure_real_apply]

-- The published example's parameter gives the page's rounded values, not exact decimals.
-- Use the mass for 0 (and for 1), subtracted from one, with the binomial formula.
example :
    let q : ℝ := 11 / 10000
    let mass := poissonBinomialPMF (fun _ : Fin 103 ↦ q)
    10715 / 100000 < 1 - mass 0 ∧ 1 - mass 0 < 10725 / 100000 ∧
      585 / 100000 < 1 - mass 0 - mass 1 ∧ 1 - mass 0 - mass 1 < 595 / 100000 := by
  dsimp only
  simp only [poissonBinomialPMF_const, Nat.choose_zero_right, Nat.choose_one_right]
  norm_num

-- A client uses the event-to-tail identity with the same two independent calls.
example : upperTail 2 (1 / 2) 2 = 1 / 4 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h := variant_panel_false_positive_rate (k := 2) (@call 2) hp call_measurable
    call_law (independent_calls 2)
  exact h.1.symm.trans two_assay_rates.2
