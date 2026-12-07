/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.SingleThresholdProphet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tie handling, no acceptance, and the two-prize sharpness example -/

open MeasureTheory ProbabilityTheory Set

private def prizes (i : Fin 2) (_ : Unit) : ℝ := if i = 0 then 1 else 2

-- The maximum is 2, so the threshold is 1. Accepting a tie gives the first prize;
-- rejecting it gives the second. A threshold above both prizes gives zero.
example : singleThresholdReward prizes (Ici 1) () = 1 ∧
    singleThresholdReward prizes (Ioi 1) () = 2 ∧
    singleThresholdReward prizes (Ioi 2) () = 0 := by
  have hlt (i j : Fin 2) : i < j ↔ i = 0 ∧ j = 1 := by
    fin_cases i <;> fin_cases j <;> decide
  have hall (p : Fin 2 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 := by
    refine ⟨fun h => ⟨h 0, h 1⟩, fun h i => ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2
  classical
  unfold singleThresholdReward
  norm_num [Fin.sum_univ_two, prizes, Set.indicator, hall, hlt]

example :
    let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    let μ := bernoulliMeasure (2 : ℝ) 0 half
    (∫ x, max (1 : ℝ) x ∂μ) = 3 / 2 ∧
      ∀ (d₁ : ℝ → Bool) (d₂ : ℝ → ℝ → Bool),
        (∫ x, if d₁ 1 then (1 : ℝ) else if d₂ 1 x then x else 0 ∂μ) ≤ 1 := by
  intro half μ
  have h := single_threshold_prophet_two_prize_sharpness half (by norm_num [half])
  norm_num [half] at h
  exact h

private def atomicPrizes (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then 1 else x

private theorem atomicPrizes_indep (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun atomicPrizes μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hcases : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
    decide
  rcases hcases S with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · have hi : (⋂ i : Fin 2, atomicPrizes i ⁻¹' sets i) =
        atomicPrizes 0 ⁻¹' sets 0 ∩ atomicPrizes 1 ⁻¹' sets 1 := by
      ext x
      simp only [mem_iInter, mem_inter_iff]
      refine ⟨fun h => ⟨h 0, h 1⟩, fun h i => ?_⟩
      fin_cases i
      · exact h.1
      · exact h.2
    simp only [Finset.mem_univ, iInter_true, Fin.prod_univ_two]
    rw [hi]
    have hpre : atomicPrizes 0 ⁻¹' sets 0 = if (1 : ℝ) ∈ sets 0 then univ else ∅ := by
      ext x
      change (1 : ℝ) ∈ sets 0 ↔ x ∈ (if (1 : ℝ) ∈ sets 0 then univ else ∅)
      split_ifs <;> simp_all
    rw [hpre]
    split_ifs <;> simp

private theorem atomicPrizes_measurable (i : Fin 2) : Measurable (atomicPrizes i) := by
  change Measurable (fun x : ℝ => if i = 0 then 1 else x)
  split_ifs
  · exact measurable_const
  · exact measurable_id

private noncomputable def atomicMax (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => atomicPrizes i x)

private theorem atomicMax_eq (x : ℝ) : atomicMax x = max 1 x := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' (fun i => atomicPrizes i x) (Finset.mem_univ 0))
      (Finset.le_sup' (fun i => atomicPrizes i x) (Finset.mem_univ 1))

private theorem atomicMax_measurable : Measurable atomicMax := by
  rw [show atomicMax = (fun x : ℝ => max 1 x) from funext atomicMax_eq]
  exact measurable_const.max measurable_id

private theorem atomicReward_nonstrict (x : ℝ) :
    singleThresholdReward atomicPrizes (Ici 1) x = 1 := by
  classical
  unfold singleThresholdReward
  rw [Fin.sum_univ_two]
  have h₀ : ∀ j : Fin 2, ¬j < 0 := fun _ => not_lt_zero
  simp [Set.indicator, h₀, atomicPrizes]

private theorem atomicReward_strict (x : ℝ) :
    singleThresholdReward atomicPrizes (Ioi 1) x = if 1 < x then x else 0 := by
  classical
  unfold singleThresholdReward
  rw [Fin.sum_univ_two]
  simp [Set.indicator, atomicPrizes]

private noncomputable def quarter : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩

private theorem atomicPrizes_nonneg (a b : ℝ) (p : Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ x ∂bernoulliMeasure a b p, ∀ i, 0 ≤ atomicPrizes i x := by
  have hx : ∀ᵐ x ∂bernoulliMeasure a b p, x ∈ Ici (0 : ℝ) := by
    apply ae_iff.mpr
    exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Ici.compl
      (fun h => h ha) (fun h => h hb)
  filter_upwards [hx] with x hx i
  by_cases hi : i = 0
  · simp [atomicPrizes, hi]
  · simpa [atomicPrizes, hi] using hx

-- Both prizes equal the median almost surely. Rejecting ties earns zero, while accepting
-- ties earns one. The two strict tail probabilities are zero and the total excess is zero.
example :
    let μ := bernoulliMeasure (1 : ℝ) 1 quarter
    (∫ x, atomicMax x ∂μ) / 2 ≤ ∫ x, singleThresholdReward atomicPrizes (Ici 1) x ∂μ ∧
    (∫ x, singleThresholdReward atomicPrizes (Ioi 1) x ∂μ) < (∫ x, atomicMax x ∂μ) / 2 := by
  intro μ
  have hlt : μ.real {x | atomicMax x < 1} = 0 :=
    bernoulliMeasure_real_apply_of_notMem_of_notMem quarter
      (measurableSet_lt atomicMax_measurable measurable_const)
      (by norm_num [atomicMax_eq]) (by norm_num [atomicMax_eq])
  have hexcess : (∑ i, ∫ x, max (atomicPrizes i x - 1) 0 ∂μ) = 0 := by
    rw [Fin.sum_univ_two]
    norm_num [μ, integral_bernoulliMeasure, atomicPrizes, smul_eq_mul]
  constructor
  · exact single_threshold_prophet_median_nonstrict atomicPrizes atomicPrizes_measurable
      (fun i => integrable_bernoulliMeasure 1 1 quarter (atomicPrizes i))
      (atomicPrizes_nonneg 1 1 quarter (by norm_num) (by norm_num)) (atomicPrizes_indep μ) 1
      (by change μ.real {x | atomicMax x < 1} ≤ 1 / 2; rw [hlt]; norm_num)
      (by change (∑ i, ∫ x, max (atomicPrizes i x - 1) 0 ∂μ) ≤ 1; rw [hexcess]; norm_num)
  · norm_num [μ, integral_bernoulliMeasure, atomicReward_strict, atomicMax_eq, smul_eq_mul]

-- The first prize is one; the second pays eight with probability one quarter, and zero otherwise.
-- The maximum has a median atom of mass three quarters. Strict acceptance earns two;
-- non-strict acceptance earns one, below half the expected maximum (11/8).
example :
    let μ := bernoulliMeasure (8 : ℝ) 0 quarter
    (∫ x, atomicMax x ∂μ) / 2 ≤ ∫ x, singleThresholdReward atomicPrizes (Ioi 1) x ∂μ ∧
    (∫ x, singleThresholdReward atomicPrizes (Ici 1) x ∂μ) < (∫ x, atomicMax x ∂μ) / 2 := by
  intro μ
  have hgt : μ.real {x | 1 < atomicMax x} = 1 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem quarter
      (measurableSet_lt measurable_const atomicMax_measurable)
      (by norm_num [atomicMax_eq]) (by norm_num [atomicMax_eq])
  have hexcess : (∑ i, ∫ x, max (atomicPrizes i x - 1) 0 ∂μ) = 7 / 4 := by
    rw [Fin.sum_univ_two]
    norm_num [μ, integral_bernoulliMeasure, atomicPrizes, quarter, smul_eq_mul]
  constructor
  · exact single_threshold_prophet_median_strict atomicPrizes atomicPrizes_measurable
      (fun i => integrable_bernoulliMeasure 8 0 quarter (atomicPrizes i))
      (atomicPrizes_nonneg 8 0 quarter (by norm_num) (by norm_num)) (atomicPrizes_indep μ) 1
      (by change μ.real {x | 1 < atomicMax x} ≤ 1 / 2; rw [hgt]; norm_num)
      (by change 1 ≤ (∑ i, ∫ x, max (atomicPrizes i x - 1) 0 ∂μ); rw [hexcess]; norm_num)
  · norm_num [μ, integral_bernoulliMeasure, atomicReward_nonstrict, atomicMax_eq, quarter,
      smul_eq_mul]

-- At this cutoff the strict rule accepts with probability exactly one half, even though the
-- maximum has an atom at the cutoff. The arbitrary-cutoff corollary guarantees half the maximum.
example :
    let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    let μ := bernoulliMeasure (8 : ℝ) 0 half
    (∫ x, atomicMax x ∂μ) / 2 ≤ ∫ x, singleThresholdReward atomicPrizes (Ioi 1) x ∂μ := by
  intro half μ
  have hR : μ.real {x | atomicMax x ≤ 1} = 1 / 2 := by
    have hr := bernoulliMeasure_real_apply_of_notMem_of_mem half
      (s := {x | atomicMax x ≤ 1}) (x := (8 : ℝ)) (y := 0)
      (measurableSet_le atomicMax_measurable measurable_const)
      (by norm_num [atomicMax_eq]) (by norm_num [atomicMax_eq])
    have he : 1 - (half : ℝ) = 1 / 2 := by norm_num [half]
    exact hr.trans he
  have h := single_threshold_reward_strict_cutoff_bound atomicPrizes atomicPrizes_measurable
    (fun i => integrable_bernoulliMeasure 8 0 half (atomicPrizes i))
    (atomicPrizes_nonneg 8 0 half (by norm_num) (by norm_num)) (atomicPrizes_indep μ) 1
  change 1 + μ.real {x | atomicMax x ≤ 1} * ((∫ x, atomicMax x ∂μ) - 2 * 1) ≤ _ at h
  rw [hR] at h
  linarith
