/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.HierarchicalMethylationIdentifiability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for hierarchical methylation mixture identifiability

A four-sample, three-site, two-cell-type, one-phenotype instance with mixed compositions,
nonzero covariate effects and a non-anchor site exercises anchor recovery of compositions,
full-rank recovery of baselines and effects, and full-rank recovery of variances.

Source: X. Luo, C. Yang and Y. Wei, "Detection of cell-type-specific risk-CpG sites in
epigenome-wide association studies", Nature Communications 10 (2019), 3113, Methods,
Eqs. (3)–(4), model likelihood, Theorem 1 and its proof,
https://doi.org/10.1038/s41467-019-10864-z.
-/

namespace DomainsTest.Biology.HierarchicalMethylationIdentifiability

open WantedExt.Biology.HierarchicalMethylationIdentifiabilityWanted
open scoped Matrix NNReal

private noncomputable def P6 : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 0, 1 / 2, 1 / 3; 0, 1, 1 / 2, 2 / 3]

private def x6 : Fin 4 → Fin 1 → ℝ := ![![0], ![0], ![1], ![1]]

private def r6 : Fin 2 → Fin 3 := ![0, 1]

private def b6 : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![7, 8]]

private def e6 : Fin 3 → Fin 2 → Fin 1 → ℝ := fun j k _ =>
  if j = 2 then (if k = 0 then 5 else 6) else 0

private def cv6 : Fin 3 → Fin 2 → ℝ≥0 := fun _ _ => 1

private def nv6 : Fin 3 → ℝ≥0 := fun _ => 1

private noncomputable def th6 : Parameters 4 3 2 1 := ⟨P6, b6, e6, cv6, nv6⟩

private theorem comp_nonneg : ∀ k i, 0 ≤ P6 k i := by
  intro k i
  fin_cases k <;> fin_cases i <;> norm_num [P6]

private theorem comp_simplex : ∀ i, ∑ k, P6 k i = 1 := by
  intro i
  fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [P6]

private theorem anchor_base : ∀ k k', b6 (r6 k) k' = if k' = k then 1 else 0 := by
  intro k k'
  fin_cases k <;> fin_cases k' <;> norm_num [r6, b6]

private theorem anchor_eff : ∀ k k' ℓ, e6 (r6 k) k' ℓ = 0 := by
  intro k k' ℓ
  fin_cases k <;> fin_cases k' <;> fin_cases ℓ <;> norm_num [r6, e6]

private theorem var_pos : ∀ i j, 0 < observedVariance th6 i j := by
  intro i j
  have hshow : observedVariance th6 i j = 1 + ∑ k, (1 : ℝ≥0) * ⟨P6 k i ^ 2, sq_nonneg _⟩ :=
    rfl
  rw [hshow]
  refine lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right ?_)
  exact Finset.sum_nonneg (fun k _ => by positivity)

private theorem meanDesign_none' {n K q : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (x : Fin n → Fin q → ℝ) (i : Fin n) (k : Fin K) :
    meanDesign P x i (none, k) = P k i := rfl

private theorem meanDesign_some' {n K q : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (x : Fin n → Fin q → ℝ) (i : Fin n) (ℓ : Fin q) (k : Fin K) :
    meanDesign P x i (some ℓ, k) = x i ℓ * P k i := rfl

private theorem varianceDesign_none' {n K : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (i : Fin n) : varianceDesign P i none = 1 := rfl

private theorem varianceDesign_some' {n K : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (i : Fin n) (k : Fin K) : varianceDesign P i (some k) = P k i ^ 2 := rfl

private def meanCols : Fin 4 → Option (Fin 1) × Fin 2 :=
  ![(none, 0), (none, 1), (some 0, 0), (some 0, 1)]

private noncomputable def Smean : Matrix (Fin 4) (Fin 4) ℝ :=
  (meanDesign P6 x6).submatrix id meanCols

private def Nmean : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 4, -3; 0, -1, -2, 3]

private theorem hSN : Smean * Nmean = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Smean, meanCols, P6, x6, Nmean,
    meanDesign_none', meanDesign_some', Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.one_apply]

private theorem meanDesign_rank : (meanDesign P6 x6).rank = (1 + 1) * 2 := by
  have hunit : IsUnit Smean := IsUnit.of_mul_eq_one Nmean hSN
  have hSrank : Smean.rank = 4 := by
    have h := Matrix.rank_of_isUnit Smean hunit
    rwa [Fintype.card_fin] at h
  have hle := Matrix.rank_submatrix_le (meanDesign P6 x6) id meanCols
  have h4le : 4 ≤ (meanDesign P6 x6).rank := by
    have hle' : Smean.rank ≤ (meanDesign P6 x6).rank := hle
    rw [hSrank] at hle'
    exact hle'
  have hle4 : (meanDesign P6 x6).rank ≤ 4 := by
    calc (meanDesign P6 x6).rank ≤ Fintype.card (Option (Fin 1) × Fin 2) :=
            Matrix.rank_le_card_width _
      _ = 4 := by simp [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have h4 : (meanDesign P6 x6).rank = 4 := le_antisymm hle4 h4le
  norm_num [h4]

private def varRows : Fin 3 → Fin 4 := ![0, 1, 2]

private def varCols : Fin 3 → Option (Fin 2) := ![none, some 0, some 1]

private theorem varRows_zero : varRows 0 = 0 := rfl

private theorem varRows_one : varRows 1 = 1 := rfl

private theorem varRows_two : varRows 2 = 2 := rfl

private theorem varCols_zero : varCols 0 = none := rfl

private theorem varCols_one : varCols 1 = some 0 := rfl

private theorem varCols_two : varCols 2 = some 1 := rfl

private noncomputable def Svar : Matrix (Fin 3) (Fin 3) ℝ :=
  (varianceDesign P6).submatrix varRows varCols

private noncomputable def Nvar : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 2, -1 / 2, 2; 3 / 2, 1 / 2, -2; 1 / 2, 3 / 2, -2]

private theorem hTN : Svar * Nvar = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Svar, P6, Nvar,
    varianceDesign_none', varianceDesign_some', Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.one_apply, varRows_zero, varRows_one, varRows_two, varCols_zero, varCols_one,
    varCols_two]

private theorem varDesign_rank : (varianceDesign P6).rank = 2 + 1 := by
  have hunit : IsUnit Svar := IsUnit.of_mul_eq_one Nvar hTN
  have hSrank : Svar.rank = 3 := by
    have h := Matrix.rank_of_isUnit Svar hunit
    rwa [Fintype.card_fin] at h
  have hle := Matrix.rank_submatrix_le (varianceDesign P6) varRows varCols
  have h3le : 3 ≤ (varianceDesign P6).rank := by
    have hle' : Svar.rank ≤ (varianceDesign P6).rank := hle
    rw [hSrank] at hle'
    exact hle'
  have hle3 : (varianceDesign P6).rank ≤ 3 := by
    calc (varianceDesign P6).rank ≤ Fintype.card (Option (Fin 2)) :=
            Matrix.rank_le_card_width _
      _ = 3 := by simp [Fintype.card_option, Fintype.card_fin]
  have h3 : (varianceDesign P6).rank = 3 := le_antisymm hle3 h3le
  norm_num [h3]

example (θ' : Parameters 4 3 2 1)
    (hComposition' : ∀ k i, 0 ≤ θ'.composition k i)
    (hSimplex' : ∀ i, ∑ k, θ'.composition k i = 1)
    (hVariance' : ∀ i j, 0 < observedVariance θ' i j)
    (hAnchorBaseline' : ∀ k k', θ'.baseline (r6 k) k' = if k' = k then 1 else 0)
    (hAnchorEffect' : ∀ k k' ℓ, θ'.effect (r6 k) k' ℓ = 0)
    (hLikelihood : ∀ O : Fin 3 → Fin 4 → ℝ, likelihood th6 x6 O = likelihood θ' x6 O) :
    θ'.composition = P6 ∧ θ'.composition 1 3 = 2 / 3 ∧ θ'.baseline 2 0 = 7 ∧
      θ'.baseline 2 1 = 8 ∧ θ'.effect 2 0 0 = 5 ∧ θ'.effect 2 1 0 = 6 ∧
      θ'.cellVariance 2 1 = 1 ∧ θ'.noiseVariance 2 = 1 := by
  have h : th6 = θ' :=
    identifiable (show (0 : ℕ) < 2 by norm_num) x6 r6 th6 θ' comp_nonneg hComposition'
      comp_simplex hSimplex' var_pos hVariance' anchor_base hAnchorBaseline' anchor_eff
      hAnchorEffect' meanDesign_rank varDesign_rank hLikelihood
  have hP : θ'.composition = P6 := by
    have hc : th6.composition = θ'.composition := congrArg Parameters.composition h
    rw [← hc]
    rfl
  have hPev : θ'.composition 1 3 = 2 / 3 := by
    have hc : th6.composition = θ'.composition := congrArg Parameters.composition h
    rw [← hc]
    rfl
  have hb0 : θ'.baseline 2 0 = 7 := by
    have hbb : th6.baseline = θ'.baseline := congrArg Parameters.baseline h
    rw [← hbb]
    rfl
  have hb1 : θ'.baseline 2 1 = 8 := by
    have hbb : th6.baseline = θ'.baseline := congrArg Parameters.baseline h
    rw [← hbb]
    rfl
  have he0 : θ'.effect 2 0 0 = 5 := by
    have hee : th6.effect = θ'.effect := congrArg Parameters.effect h
    rw [← hee]
    rfl
  have he1 : θ'.effect 2 1 0 = 6 := by
    have hee : th6.effect = θ'.effect := congrArg Parameters.effect h
    rw [← hee]
    rfl
  have hcv : θ'.cellVariance 2 1 = 1 := by
    have hcc : th6.cellVariance = θ'.cellVariance := congrArg Parameters.cellVariance h
    rw [← hcc]
    rfl
  have hnv : θ'.noiseVariance 2 = 1 := by
    have hnn : th6.noiseVariance = θ'.noiseVariance := congrArg Parameters.noiseVariance h
    rw [← hnn]
    rfl
  exact ⟨hP, hPev, hb0, hb1, he0, he1, hcv, hnv⟩

end DomainsTest.Biology.HierarchicalMethylationIdentifiability
