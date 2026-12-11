/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RescaledVolumeRowMultiplicity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# A three-row example for determinant-reweighted sampling

For the single column `(1, 2, 0)` and uniform proposal, we enumerate the nine ordered
pairs, including repetitions. Their expected multiplicities are not the IID ones. The
zero row can occur alongside a nonzero row, but has no mass in a sample of size one.
-/

open Matrix Finset

namespace SampleCount.UnequalLeverage

/- The design with one column and entries `1, 2, 0`. -/
private def design : Matrix (Fin 3) (Fin 1) ℝ := fun i _ ↦ ![1, 2, 0] i

/- The uniform proposal on the three rows. -/
private noncomputable def proposal : Fin 3 → ℝ := fun _ ↦ 1 / 3

private lemma proposal_pos (i : Fin 3) : 0 < proposal i := by norm_num [proposal]

private lemma proposal_sum : ∑ i, proposal i = 1 := by norm_num [proposal]

/- The original Gram matrix, before any rows are sampled. -/
private lemma design_gram : designᵀ * design = !![(5 : ℝ)] := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, design]

private lemma design_rank : design.rank = 1 := by
  rw [← Matrix.rank_transpose_mul_self design, design_gram]
  apply Matrix.rank_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
  norm_num

/- The three leverage scores, computed with the inverse of the original Gram matrix. -/
private lemma design_leverage (i : Fin 3) :
    design i ⬝ᵥ ((designᵀ * design)⁻¹ *ᵥ design i) = ![1 / 5, 4 / 5, 0] i := by
  rw [design_gram]
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Matrix.inv_subsingleton, design,
    Ring.inverse_eq_inv]

/- The determinant weight for this design and proposal, with the sample size left free. -/
private noncomputable abbrev weight {k : ℕ} (π : Fin k → Fin 3) : ℝ :=
  (∏ t, proposal (π t)) *
    (∑ t, (proposal (π t))⁻¹ • Matrix.vecMulVec (design (π t)) (design (π t))).det

/- The row multiplicity, including repetitions. -/
private abbrev count {k : ℕ} (π : Fin k → Fin 3) (i : Fin 3) : ℕ :=
  (Finset.univ.filter fun t ↦ π t = i).card

/- Normalized weighted mean multiplicity, as a sum over ordered samples. -/
private noncomputable abbrev meanCount (k : ℕ) (i : Fin 3) : ℝ :=
  (∑ π : Fin k → Fin 3, weight π * (count π i : ℝ)) / ∑ π : Fin k → Fin 3, weight π

private lemma sum_pairs (f : (Fin 2 → Fin 3) → ℝ) :
    ∑ π, f π = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

/- Both slots contribute to the sampled Gram scalar, even when they select the same row. -/
private lemma pair_weight (a b : Fin 3) :
    weight ![a, b] = (1 / 9) * (3 * (design a 0 ^ 2 + design b 0 ^ 2)) := by
  simp [weight, proposal, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  ring

private lemma pair_count (a b i : Fin 3) :
    (count ![a, b] i : ℝ) = (if a = i then 1 else 0) + (if b = i then 1 else 0) := by
  rw [count, Finset.natCast_card_filter, Fin.sum_univ_two]
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]

/- Total mass of the nine ordered pairs. -/
private lemma pair_total : ∑ π : Fin 2 → Fin 3, weight π = 10 := by
  rw [sum_pairs]
  norm_num [pair_weight, Fin.sum_univ_three, design]

/- Direct enumeration gives a positive count even for the zero-leverage third row. -/
private lemma pair_mean (i : Fin 3) : meanCount 2 i = ![8 / 15, 17 / 15, 1 / 3] i := by
  rw [meanCount, pair_total, sum_pairs]
  fin_cases i <;> norm_num [pair_weight, pair_count, Fin.sum_univ_three, design]

/- With one more draw than columns, the mean count is the proposal plus the leverage. -/
private lemma pair_mean_eq_proposal_add_leverage (i : Fin 3) :
    meanCount 2 i = proposal i + design i ⬝ᵥ ((designᵀ * design)⁻¹ *ᵥ design i) := by
  rw [pair_mean, design_leverage]
  fin_cases i <;> norm_num [proposal]

/- Without the determinant factor the independent draws have mean count `2/3` for every row. -/
private lemma iid_pair_mean (i : Fin 3) :
    (∑ π : Fin 2 → Fin 3, (∏ t, proposal (π t)) * (count π i : ℝ)) = 2 / 3 := by
  rw [sum_pairs]
  fin_cases i <;> norm_num [proposal, Fin.sum_univ_three, pair_count]

private lemma pair_mean_ne_iid (i : Fin 3) : meanCount 2 i ≠ 2 * proposal i := by
  rw [pair_mean]
  fin_cases i <;> norm_num [proposal]

/- A positive-weight pair contains the zero-leverage row in its first slot. -/
private lemma zero_row_pair : weight ![2, 0] = 1 / 3 := by norm_num [pair_weight, design]

private lemma sum_singles (f : (Fin 1 → Fin 3) → ℝ) :
    ∑ π, f π = ∑ a, f (fun _ ↦ a) := by
  exact ((Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp f).symm

private lemma single_weight (a : Fin 3) :
    weight (fun _ : Fin 1 ↦ a) = design a 0 ^ 2 := by
  simp [weight, proposal, Matrix.vecMulVec_apply]
  ring

private lemma single_count (a i : Fin 3) :
    (count (fun _ : Fin 1 ↦ a) i : ℝ) = if a = i then 1 else 0 := by
  by_cases h : a = i <;> simp [count, h]

private lemma single_total : ∑ π : Fin 1 → Fin 3, weight π = 5 := by
  rw [sum_singles]
  norm_num [single_weight, Fin.sum_univ_three, design]

/- At the boundary `k = d = 1`, enumeration gives just the original leverage. -/
private lemma single_mean_eq_leverage (i : Fin 3) :
    meanCount 1 i = design i ⬝ᵥ ((designᵀ * design)⁻¹ *ᵥ design i) := by
  rw [design_leverage, meanCount, single_total, sum_singles]
  fin_cases i <;> norm_num [single_weight, single_count, Fin.sum_univ_three, design]

-- The general theorem gives the same value for the zero row, including positivity of total mass.
example : (0 < ∑ π : Fin 2 → Fin 3, weight π) ∧ meanCount 2 2 = 1 / 3 := by
  obtain ⟨hp, hm⟩ := design.rescaled_volume_expected_row_count (k := 2) proposal 2 design_rank
    proposal_pos proposal_sum (by decide)
  refine ⟨hp, ?_⟩
  rw [design_leverage] at hm
  simpa [proposal, meanCount, weight, count] using hm

end SampleCount.UnequalLeverage
