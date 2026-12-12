/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MINQUESummaryStatistics

import DomainsTest.Biology.StatisticalGenetics.GREML

/-!
# Tests for MINQUE summary statistics

Two centred orthogonal marker columns give an invertible moment matrix, nonzero weighted
quadratic forms, and a nonzero residual-variance model on the existing four-point probability
space. The tests also cover singular moment matrices and the orthonormal-vector obstruction.
-/

open Matrix MeasureTheory
open WantedExt.Biology.MINQUESummaryStatisticsWanted
open MathlibExt.Biology.StatisticalGenetics
open MathlibExtTest.Biology.StatisticalGenetics.GREML (μ4 had integral_μ4)

namespace DomainsTest.Biology.MINQUESummaryStatistics

private def x : Fin 4 → ℝ := ![1, 1, -1, -1]
private def z : Fin 4 → ℝ := ![1, -1, 1, -1]
private def r : Fin 4 → ℝ := ![1, -1, -1, 1]
private def sizes : Fin 2 → ℕ := fun _ => 1
private def markers (i : Fin 2) : Matrix (Fin 4) (Fin (sizes i)) ℝ :=
  Matrix.of (fun a _ => if i = 0 then x a else z a)
private def weights (i : Fin 2) : Fin (sizes i) → ℝ := fun _ => 1
private noncomputable def forms (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  weightedForm (markers i) (weights i)

private theorem sizes_pos (i : Fin 2) : 0 < sizes i := by norm_num [sizes]

private theorem markers_centered (i : Fin 2) (l : Fin (sizes i)) :
    ∑ a, markers i a l = 0 := by
  fin_cases i <;> norm_num [markers, x, z, Fin.sum_univ_four]

private theorem markers_norm (i : Fin 2) (l : Fin (sizes i)) :
    (fun a => markers i a l) ⬝ᵥ (fun a => markers i a l) = 4 := by
  fin_cases i <;> norm_num [markers, x, z, dotProduct, Fin.sum_univ_four]

private theorem moment_values : momentMatrix sizes markers forms =
    !![32 / 3, -16 / 3; -16 / 3, 32 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [momentMatrix, forms, weightedForm, centeringAdjustment, centeringMatrix,
      GREML.grm, markers, sizes, weights, x, z, trace, diag, Matrix.mul_apply,
      Matrix.sum_apply, vecMulVec_apply, Fin.sum_univ_four, Fin.sum_univ_one]

private theorem moment_unit : IsUnit (momentMatrix sizes markers forms).det := by
  rw [moment_values, Matrix.det_fin_two]
  norm_num

example : (momentMatrix sizes markers forms).det = 256 / 3 := by
  rw [moment_values, Matrix.det_fin_two]
  norm_num

example : quadratic (forms 0) x = 32 / 3 ∧ quadratic (forms 1) x = -16 / 3 := by
  norm_num [quadratic, forms, weightedForm, centeringAdjustment, centeringMatrix,
    markers, sizes, weights, x, z, mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply,
    Fin.sum_univ_four, Fin.sum_univ_one]

example : estimate sizes markers forms x = ![1, 0] := by
  have hq : (fun i => quadratic (forms i) x) = momentMatrix sizes markers forms *ᵥ ![1, 0] := by
    rw [moment_values]
    ext i
    fin_cases i <;>
      norm_num [quadratic, forms, weightedForm, centeringAdjustment, centeringMatrix,
        markers, sizes, weights, x, z, mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply,
        Fin.sum_univ_four, Fin.sum_univ_one, Fin.sum_univ_two]
  rw [estimate, hq, mulVec_mulVec, nonsing_inv_mul _ moment_unit, one_mulVec]

example : (∀ i, (forms i).IsSymm ∧ trace (forms i * centeringMatrix 4) = 0) ∧
    quadratic (forms 0) x = 4 * sampleVariance x *
      (marginalScore (markers 0) x ⟨0, by norm_num [sizes]⟩ ^ 2 - 1) := by
  have h := (minque_summary_statistics.{0} 4 2 sizes markers (by decide) sizes_pos
    markers_centered).2.1 weights (by intro i l; norm_num [weights]) markers_norm
  refine ⟨h.1, ?_⟩
  have hc : centeringMatrix 4 *ᵥ x = x := by
    ext a
    fin_cases a <;> norm_num [centeringMatrix, x, mulVec, dotProduct, Fin.sum_univ_four]
  have hs : 0 < sampleVariance x := by
    norm_num [sampleVariance, x, dotProduct, Fin.sum_univ_four]
  have ht := (h.2.2 x hc hs).1 0
  have hs1 : (∑ l : Fin (sizes 0), (marginalScore (markers 0) x l ^ 2 - 1)) =
      marginalScore (markers 0) x ⟨0, by norm_num [sizes]⟩ ^ 2 - 1 :=
    Fin.sum_univ_one _
  simp only [weights, one_mul, hs1] at ht
  simpa only [sizes, Nat.cast_one, Nat.cast_ofNat, div_one, forms] using ht

example : momentMatrix sizes markers forms 0 1 = -16 / 3 := by
  have h := (minque_summary_statistics.{0} 4 2 sizes markers (by decide) sizes_pos
    markers_centered).2.1 weights (by intro i l; norm_num [weights]) markers_norm
  change momentMatrix sizes markers (fun i => weightedForm (markers i) (weights i)) 0 1 = _
  rw [h.2.1 0 1]
  norm_num [sizes, weights, markers, x, z, centeringAdjustment, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_one]

private def weightedSizes : Fin 2 → ℕ := ![2, 1]
private def weightedMarkers (i : Fin 2) : Matrix (Fin 4) (Fin (weightedSizes i)) ℝ :=
  Matrix.of (fun a l => if i = 0 ∧ l.val = 0 then x a else z a)
private def markerWeights (i : Fin 2) : Fin (weightedSizes i) → ℝ :=
  fun l => if i = 0 then if l.val = 0 then 1 else 2 else 3
private noncomputable def weightedForms (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  weightedForm (weightedMarkers i) (markerWeights i)

private theorem weightedSizes_pos (i : Fin 2) : 0 < weightedSizes i := by
  fin_cases i <;> norm_num [weightedSizes]

private theorem weightedMarkers_centered (i : Fin 2) (l : Fin (weightedSizes i)) :
    ∑ a, weightedMarkers i a l = 0 := by
  fin_cases i <;> fin_cases l <;>
    norm_num [weightedMarkers, x, z, Fin.sum_univ_four]

private theorem weightedMarkers_norm (i : Fin 2) (l : Fin (weightedSizes i)) :
    (fun a => weightedMarkers i a l) ⬝ᵥ (fun a => weightedMarkers i a l) = 4 := by
  fin_cases i <;> fin_cases l <;>
    norm_num [weightedMarkers, x, z, dotProduct, Fin.sum_univ_four]

private theorem markerWeights_nonneg (i : Fin 2) (l : Fin (weightedSizes i)) :
    0 ≤ markerWeights i l := by
  fin_cases i <;> fin_cases l <;> norm_num [markerWeights]

example : centeringAdjustment 4 (weightedSizes 0) (markerWeights 0) = 2 ∧
    centeringAdjustment 4 (weightedSizes 1) (markerWeights 1) = 4 := by
  have hsum {M : Type} [AddCommMonoid M] (f : Fin (weightedSizes 0) → M) :
      ∑ l, f l = f ⟨0, by norm_num [weightedSizes]⟩ + f ⟨1, by norm_num [weightedSizes]⟩ :=
    Fin.sum_univ_two f
  norm_num [centeringAdjustment, weightedSizes, markerWeights,
    Fin.sum_univ_one, hsum]

example : momentMatrix weightedSizes weightedMarkers weightedForms = !![4, 8; 8, 32] := by
  have hsum {M : Type} [AddCommMonoid M] (f : Fin (weightedSizes 0) → M) :
      ∑ l, f l = f ⟨0, by norm_num [weightedSizes]⟩ + f ⟨1, by norm_num [weightedSizes]⟩ :=
    Fin.sum_univ_two f
  have h := (minque_summary_statistics.{0} 4 2 weightedSizes weightedMarkers (by decide)
    weightedSizes_pos weightedMarkers_centered).2.1 markerWeights markerWeights_nonneg
    weightedMarkers_norm
  have h00 := h.2.1 0 0
  have h01 := h.2.1 0 1
  have h10 := h.2.1 1 0
  have h11 := h.2.1 1 1
  norm_num [weightedSizes, markerWeights, weightedMarkers, x, z, centeringAdjustment,
    dotProduct, Fin.sum_univ_four, hsum, Fin.sum_univ_one] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

example : (∀ i, quadratic (weightedForms i) z =
    4 * sampleVariance z / weightedSizes i *
      ∑ l, markerWeights i l * (marginalScore (weightedMarkers i) z l ^ 2 - 1)) ∧
    quadratic (weightedForms 0) z = 8 ∧ quadratic (weightedForms 1) z = 32 := by
  have hsum {M : Type} [AddCommMonoid M] (f : Fin (weightedSizes 0) → M) :
      ∑ l, f l = f ⟨0, by norm_num [weightedSizes]⟩ + f ⟨1, by norm_num [weightedSizes]⟩ :=
    Fin.sum_univ_two f
  have h := (minque_summary_statistics.{0} 4 2 weightedSizes weightedMarkers (by decide)
    weightedSizes_pos weightedMarkers_centered).2.1 markerWeights markerWeights_nonneg
    weightedMarkers_norm
  have hc : centeringMatrix 4 *ᵥ z = z := by
    ext a
    fin_cases a <;> norm_num [centeringMatrix, z, mulVec, dotProduct, Fin.sum_univ_four]
  have hs : 0 < sampleVariance z := by
    norm_num [sampleVariance, z, dotProduct, Fin.sum_univ_four]
  refine ⟨(h.2.2 z hc hs).1, ?_⟩
  simp only [weightedForms, weightedForm, centeringAdjustment, hsum]
  norm_num [quadratic, weightedForms, weightedForm, centeringAdjustment, centeringMatrix,
    weightedMarkers, weightedSizes, markerWeights, x, z, mulVec, dotProduct,
    Matrix.sum_apply, vecMulVec_apply, Fin.sum_univ_four, hsum,
    Fin.sum_univ_one]

private noncomputable def phenotype (ω : Fin 4) (a : Fin 4) : ℝ :=
  2 * had 1 ω * x a + 3 * had 2 ω * z a + had 3 ω * r a
private def variances : Fin 2 → ℝ := ![3, 8]

private theorem phenotype_mean (a : Fin 4) : ∫ ω, phenotype ω a ∂μ4 = 0 := by
  fin_cases a <;> norm_num [integral_μ4, phenotype, had, x, z, r]

private theorem phenotype_moments (a b : Fin 4) :
    ∫ ω, phenotype ω a * phenotype ω b ∂μ4 = partitionCov sizes markers variances 4 a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [integral_μ4, phenotype, had, x, z, r, partitionCov, markers, sizes,
      variances, GREML.grm, centeringMatrix, Matrix.sum_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]

example : (∫ ω, quadratic (forms 0) (phenotype ω) ∂μ4) = -32 / 3 ∧
    (∫ ω, estimate sizes markers forms (phenotype ω) 0 ∂μ4) = 3 ∧
    (∫ ω, estimate sizes markers forms (phenotype ω) 1 ∂μ4) = 8 := by
  have hw := (minque_summary_statistics.{0} 4 2 sizes markers (by decide) sizes_pos
    markers_centered).2.1 weights (by intro i l; norm_num [weights]) markers_norm
  have h := (minque_summary_statistics.{0} 4 2 sizes markers (by decide) sizes_pos
    markers_centered).1 (Fin 4) μ4 phenotype variances 4
    (by intro i; fin_cases i <;> norm_num [variances]) (by norm_num)
    (fun _ => MemLp.of_discrete) phenotype_mean phenotype_moments forms
    (fun i => (hw.1 i).1) (fun i => (hw.1 i).2)
  refine ⟨?_, (h.2 moment_unit 0).2, (h.2 moment_unit 1).2⟩
  rw [(h.1 0).2, moment_values]
  norm_num [variances, Fin.sum_univ_two]

private def duplicateMarkers (_ : Fin 2) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of (fun a _ => x a)
private noncomputable def duplicateForms (_ : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  weightedForm (duplicateMarkers 0) (fun _ => 1)

example (y : Fin 4 → ℝ) : estimate sizes duplicateMarkers duplicateForms y = 0 := by
  have hdet : (momentMatrix sizes duplicateMarkers duplicateForms).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [momentMatrix, of_apply, duplicateForms, duplicateMarkers]
    ring
  have hsing : ¬ IsUnit (momentMatrix sizes duplicateMarkers duplicateForms).det := by
    rw [hdet]
    exact not_isUnit_zero
  simp [estimate, Matrix.nonsing_inv_apply_not_isUnit _ hsing]

example :
    quadratic (vecMulVec (x / 2) (x / 2) - vecMulVec (z / 2) (z / 2) +
      vecMulVec (x / 2) (z / 2) + vecMulVec (z / 2) (x / 2)) (x / 2 + z / 2) = 2 ∧
    quadratic (vecMulVec (x / 2) (x / 2) - vecMulVec (z / 2) (z / 2) +
      vecMulVec (x / 2) (z / 2) + vecMulVec (z / 2) (x / 2)) (x / 2 - z / 2) = -2 ∧
    marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt 4 * (x / 2) a))
      (x / 2 + z / 2) 0 =
      marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt 4 * (x / 2) a))
        (x / 2 - z / 2) 0 ∧
    ¬ ∃ f : ℝ → ℝ → ℝ, ∀ y : Fin 4 → ℝ,
    centeringMatrix 4 *ᵥ y = y →
      quadratic (vecMulVec (x / 2) (x / 2) - vecMulVec (z / 2) (z / 2) +
        vecMulVec (x / 2) (z / 2) + vecMulVec (z / 2) (x / 2)) y =
          f ((x / 2) ⬝ᵥ y) (y ⬝ᵥ y) := by
  have hu : centeringMatrix 4 *ᵥ (x / 2) = x / 2 := by
    ext a
    fin_cases a <;> norm_num [centeringMatrix, x, mulVec, dotProduct, Fin.sum_univ_four]
  have hv : centeringMatrix 4 *ᵥ (z / 2) = z / 2 := by
    ext a
    fin_cases a <;> norm_num [centeringMatrix, z, mulVec, dotProduct, Fin.sum_univ_four]
  have huu : (x / 2) ⬝ᵥ (x / 2) = 1 := by
    norm_num [x, dotProduct, Fin.sum_univ_four]
  have hvv : (z / 2) ⬝ᵥ (z / 2) = 1 := by
    norm_num [z, dotProduct, Fin.sum_univ_four]
  have huv : (x / 2) ⬝ᵥ (z / 2) = 0 := by
    norm_num [x, z, dotProduct, Fin.sum_univ_four]
  have h := (minque_summary_statistics.{0} 4 2 sizes markers (by decide) sizes_pos
    markers_centered).2.2 (x / 2) (z / 2) hu hv huu hvv huv
  obtain ⟨_, _, _, _, _, hscore, hqplus, hqminus, hno⟩ := h
  exact ⟨hqplus, hqminus, hscore, hno⟩

end DomainsTest.Biology.MINQUESummaryStatistics
