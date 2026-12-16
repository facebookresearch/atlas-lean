/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.Skygrid
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the skygrid multilocus coalescent model

The grid `x₁ = 1 < x₂ = 2` (cutoff `2`, two equally spaced points) and two loci: three genes
sampled at time `0` that coalesce at times `1/2` and `3/2`, and two genes sampled at times `0`
and `1` that coalesce at time `5/2`. From the definitions: the cells, the part lengths, the
coalescence counts `c = (1, 1, 1)`, the exposures `β = (2, 3/2, 1/2)` and the constant `3`, and
the likelihood at `γ = 0` from its factors; then the likelihood from
`likelihood_eq_coalConstant_mul_exp`, the variable-size coalescent form of one interval, the second
derivative of the log-likelihood (the example satisfies the hypothesis of
`deriv_deriv_log_likelihood_update`), the posterior at a point and its sign, the source's gamma
prior, and a grid with no points.
-/

open Real MeasureTheory ProbabilityTheory Finset
open Domains.Biology.PopulationGenetics.Coalescent.Skygrid

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.Skygrid

/-- The grid points `x₁ = 1` and `x₂ = 2`. -/
def x : Fin 2 → ℝ := ![1, 2]

lemma x_mono : Monotone x := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [x]

/-! ### The cells `(-∞, 1]`, `(1, 2]` and `(2, ∞)` -/

lemma cell_preimage_zero : cell x ⁻¹' {0} = Set.Iic 1 := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic]
  rw [cell_eq_iff x_mono]
  simp [x]

lemma cell_preimage_one : cell x ⁻¹' {1} = Set.Ioc 1 2 := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
  rw [cell_eq_iff x_mono]
  simp [Fin.forall_fin_two, x]

lemma cell_preimage_two : cell x ⁻¹' {2} = Set.Ioi 2 := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]
  rw [cell_eq_iff x_mono]
  simp [Fin.forall_fin_two, x]

lemma cellLength_zero (I : LineageInterval) :
    cellLength x I 0 = max (min I.stop 1 - I.start) 0 := by
  rw [cellLength, cell_preimage_zero, Set.Ioc_inter_Iic, Real.volume_real_Ioc]

lemma cellLength_one (I : LineageInterval) :
    cellLength x I 1 = max (min I.stop 2 - max I.start 1) 0 := by
  rw [cellLength, cell_preimage_one, Set.Ioc_inter_Ioc, Real.volume_real_Ioc]

lemma cellLength_two (I : LineageInterval) :
    cellLength x I 2 = max (I.stop - max I.start 2) 0 := by
  rw [cellLength, cell_preimage_two, Set.Ioc_inter_Ioi, Real.volume_real_Ioc]

lemma cell_of_le {t : ℝ} (ht : t ≤ 1) : cell x t = 0 :=
  (Set.ext_iff.mp cell_preimage_zero t).mpr ht

lemma cell_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc 1 2) : cell x t = 1 :=
  (Set.ext_iff.mp cell_preimage_one t).mpr ht

lemma cell_of_lt {t : ℝ} (ht : 2 < t) : cell x t = 2 :=
  (Set.ext_iff.mp cell_preimage_two t).mpr ht

/-! ### Two loci -/

/-- Three genes sampled at time `0`, coalescing at `1/2` and `3/2`. -/
noncomputable def locus₀ : List LineageInterval := [⟨0, 1 / 2, 3, true⟩, ⟨1 / 2, 3 / 2, 2, true⟩]

/-- Two genes sampled at times `0` and `1`, coalescing at `5/2`. -/
noncomputable def locus₁ : List LineageInterval := [⟨0, 1, 1, false⟩, ⟨1, 5 / 2, 2, true⟩]

/-- The genealogies of the two loci. -/
noncomputable def g : Fin 2 → List LineageInterval := ![locus₀, locus₁]

lemma cell_half : cell x (1 / 2) = 0 := cell_of_le (by norm_num)
lemma cell_half' : cell x 2⁻¹ = 0 := cell_of_le (by norm_num)
lemma cell_three_halves : cell x (3 / 2) = 1 := cell_of_mem_Ioc ⟨by norm_num, by norm_num⟩
lemma cell_one : cell x 1 = 0 := cell_of_le le_rfl
lemma cell_five_halves : cell x (5 / 2) = 2 := cell_of_lt (by norm_num)

/-- One coalescence in each cell. -/
lemma coalCount_eq : ∀ k, coalCount x g k = 1 := by
  intro k
  fin_cases k <;>
    simp [coalCount, g, locus₀, locus₁, coalescesIn, cell_half', cell_three_halves,
      cell_five_halves, Fin.sum_univ_two]

/-- The exposures `β = (3 · 1/2 + 1/2, 1/2 + 1, 1/2) = (2, 3/2, 1/2)`. -/
lemma exposure_eq : exposure x g 0 = 2 ∧ exposure x g 1 = 3 / 2 ∧ exposure x g 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [exposure, g, locus₀, locus₁, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      cellLength_zero, cellLength_one, cellLength_two] <;>
    norm_num [Nat.choose]

/-- The constant `C(3, 2) · C(2, 2) · C(2, 2) = 3`. -/
lemma coalConstant_eq : coalConstant g = 3 := by
  simp [coalConstant, g, locus₀, locus₁, Nat.choose]

/-- The likelihood at `γ = 0`, from the factors of the parts:
`3 e^{-3/2} · e^{-1/2} e^{-1/2} · 1 · e^{-1} e^{-1/2} = 3 e^{-4}`. -/
example : likelihood x g 0 = 3 * exp (-4) := by
  simp only [likelihood, intervalLikelihood, pieceFactor, coalescesIn, g, locus₀, locus₁,
    Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, cellLength_zero, cellLength_one, cellLength_two, cell_half, cell_three_halves,
    cell_five_halves, cell_one, Pi.zero_apply, exp_zero]
  norm_num [Nat.choose]
  simp only [mul_assoc, ← exp_add]
  norm_num

/-- The likelihood by `likelihood_eq_coalConstant_mul_exp`:
`3 exp (-(γ₀ + γ₁ + γ₂) - 2 e^{-γ₀} - (3/2) e^{-γ₁} - (1/2) e^{-γ₂})`. -/
example (γ : Fin 3 → ℝ) : likelihood x g γ = 3 * exp (-(γ 0) - 2 * exp (-γ 0) +
    (-(γ 1) - 3 / 2 * exp (-γ 1)) + (-(γ 2) - 1 / 2 * exp (-γ 2))) := by
  obtain ⟨h0, h1, h2⟩ := exposure_eq
  rw [likelihood_eq_coalConstant_mul_exp, coalConstant_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    coalCount_eq, h0, h1, h2, Nat.cast_one, one_mul, add_zero]
  congr 2
  ring

/-- The interval `(1, 5/2]` with two lineages at `γ = 0`: `N_e = 1`, so its factors multiply to
`exp (-∫_1^{5/2} dt) = exp (-3/2)`, which `intervalLikelihood_eq_integral` also gives. -/
example : intervalLikelihood x 0 ⟨1, 5 / 2, 2, true⟩ = exp (-(3 / 2)) := by
  rw [intervalLikelihood_eq_integral x 0 (by norm_num)]
  simp [popSize]
  norm_num

example : intervalLikelihood x 0 ⟨1, 5 / 2, 2, true⟩ = exp (-(3 / 2)) := by
  simp only [intervalLikelihood, pieceFactor, coalescesIn, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, cellLength_zero,
    cellLength_one, cellLength_two, cell_five_halves, Pi.zero_apply, exp_zero]
  norm_num [Nat.choose, ← exp_add]

/-- The parts of `(1/2, 3/2]` add up to its length `1`. -/
example : ∑ k, cellLength x ⟨1 / 2, 3 / 2, 2, true⟩ k = 1 := by
  rw [sum_cellLength]
  norm_num

/-- Every coalescence of the example has at least two lineages. -/
lemma g_coalescence : ∀ j, ∀ I ∈ g j, I.coalescence = true → 2 ≤ I.lineages := by
  intro j
  fin_cases j <;> simp [g, locus₀, locus₁]

/-- In `γ₀` the second derivative of the log-likelihood is `-(2 e^{-t})`. -/
example (γ : Fin 3 → ℝ) (t : ℝ) :
    deriv (deriv fun t => log (likelihood x g (Function.update γ 0 t))) t = -(2 * exp (-t)) := by
  rw [deriv_deriv_log_likelihood_update x g_coalescence, exposure_eq.1]

/-- The posterior with `a = b = 1` at `γ = 0`, `τ = 1`: `3 e^{-4} · 1 · e^{-1} = 3 e^{-5}`. -/
example : posterior 1 1 x g 0 1 = 3 * exp (-5) := by
  have hlik : likelihood x g 0 = 3 * exp (-4) := by
    obtain ⟨h0, h1, h2⟩ := exposure_eq
    rw [likelihood_eq_coalConstant_mul_exp, coalConstant_eq, Fin.sum_univ_three]
    simp only [coalCount_eq, h0, h1, h2, Pi.zero_apply, neg_zero, exp_zero]
    norm_num
  rw [posterior, hlik, randomWalkPriorDensity, gammaPDFReal]
  simp
  rw [mul_assoc, ← exp_add]
  norm_num

/-- The posterior is nonnegative for a positive shape and rate, and `0` at a negative precision,
where the gamma factor vanishes. -/
example (γ : Fin 3 → ℝ) (τ : ℝ) : 0 ≤ posterior 1 1 x g γ τ ∧ posterior 1 1 x g γ (-1) = 0 :=
  ⟨posterior_nonneg one_pos one_pos x g γ τ, by norm_num [posterior, gammaPDFReal]⟩

/-- The source's gamma prior on the precision, shape and rate `0.001`, has mean `1` and variance
`1000`. -/
example : ∫ τ, τ ∂gammaMeasure 0.001 0.001 = 1 ∧ variance id (gammaMeasure 0.001 0.001) = 1000 := by
  refine ⟨?_, ?_⟩
  · rw [integral_id_gammaMeasure (by norm_num) (by norm_num)]
    norm_num
  · rw [variance_id_gammaMeasure (by norm_num) (by norm_num)]
    norm_num

/-- With no grid point, every time is in the single cell: the constant-size coalescent. -/
example (y : Fin 0 → ℝ) (t : ℝ) : cell y t = 0 := Fin.ext (Nat.lt_one_iff.mp (cell y t).isLt)

end DomainsTest.Biology.PopulationGenetics.Coalescent.Skygrid
