/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LinearModel.TotalSumSquares
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

open Matrix WithLp
open MathlibExt.Probability.FiniteProbability MathlibExt.Probability.Statistics.LinearModel

namespace MathlibExtTest.Probability.Statistics.LinearModel.TotalSumSquares

private def response : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 3]

private theorem response_nonconstant : ¬ ∃ c : ℝ, ∀ i, response i = c := by
  rintro ⟨c, hc⟩
  have h₀ := hc 0
  have h₁ := hc 1
  change (1 : ℝ) = c at h₀
  change (3 : ℝ) = c at h₁
  norm_num [← h₀] at h₁

private def duplicateIntercept : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

private theorem duplicateIntercept_apply (β : EuclideanSpace ℝ (Fin 2)) :
    duplicateIntercept.toEuclideanLin β = toLp 2 ![β 0 + β 1, β 0 + β 1] := by
  ext i
  fin_cases i <;> simp [duplicateIntercept, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

private theorem duplicateIntercept_one :
    toLp 2 (fun _ : Fin 2 => (1 : ℝ)) ∈ duplicateIntercept.toEuclideanLin.range := by
  refine ⟨toLp 2 ![1, 0], ?_⟩
  rw [duplicateIntercept_apply]
  ext i
  fin_cases i <;> norm_num [PiLp.toLp_apply]

private theorem duplicateIntercept_projection :
    duplicateIntercept.toEuclideanLin.range.starProjection response = toLp 2 ![2, 2] := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨toLp 2 ![2, 0], ?_⟩
    rw [duplicateIntercept_apply]
    norm_num [PiLp.toLp_apply]
  · rintro w ⟨β, rfl⟩
    rw [duplicateIntercept_apply, PiLp.inner_apply, Fin.sum_univ_two]
    change (β 0 + β 1) * (1 - 2) + (β 0 + β 1) * (3 - 2) = 0
    ring

-- A rank-deficient design with an intercept fits a constant; all variation is residual.
example :
    let f := duplicateIntercept.toEuclideanLin.range.starProjection response
    let μ := sampleMean (fun i => response i)
    (∑ i, (response i - μ) ^ 2) = (∑ i, (f i - μ) ^ 2) + ∑ i, (response i - f i) ^ 2 :=
  least_squares_total_sum_squares duplicateIntercept response duplicateIntercept_one

example :
    let f := duplicateIntercept.toEuclideanLin.range.starProjection response
    let μ := sampleMean (fun i => response i)
    let tss := ∑ i, (response i - μ) ^ 2
    let rss := ∑ i, (response i - f i) ^ 2
    0 < tss ∧ 1 - rss / tss ∈ Set.Icc (0 : ℝ) 1 :=
  least_squares_rSquared_mem_Icc duplicateIntercept response duplicateIntercept_one
    response_nonconstant

example :
    let f := duplicateIntercept.toEuclideanLin.range.starProjection response
    let μ := sampleMean (fun i => response i)
    (∑ i, (response i - μ) ^ 2) = 2 ∧ (∑ i, (f i - μ) ^ 2) = 0 ∧
      (∑ i, (response i - f i) ^ 2) = 2 ∧
      1 - (∑ i, (response i - f i) ^ 2) / (∑ i, (response i - μ) ^ 2) = 0 := by
  dsimp only
  rw [duplicateIntercept_projection, sampleMean_eq_sum_div]
  norm_num [response, PiLp.toLp_apply, Fin.sum_univ_two]

-- The identity design fits exactly, so the upper endpoint is attainable.
example :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f := X.toEuclideanLin.range.starProjection response
    let μ := sampleMean (fun i => response i)
    1 - (∑ i, (response i - f i) ^ 2) / (∑ i, (response i - μ) ^ 2) = 1 := by
  intro X f μ
  have hX : X.toEuclideanLin = LinearMap.id := by simp [X]
  have hf : f = response := by
    change X.toEuclideanLin.range.starProjection response = response
    rw [hX]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨response, rfl⟩
  simp [hf]

private def noIntercept : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

private theorem noIntercept_apply (β : EuclideanSpace ℝ (Fin 1)) :
    noIntercept.toEuclideanLin β = toLp 2 ![β 0, 0] := by
  ext i
  fin_cases i <;> simp [noIntercept, Matrix.toLpLin_apply, dotProduct]

-- Without the constant vector, the response (0, 1) fits zero and the centered identity fails.
example :
    let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 1]
    let f := noIntercept.toEuclideanLin.range.starProjection y
    let μ := sampleMean (fun i => y i)
    (∑ i, (y i - μ) ^ 2) ≠ (∑ i, (f i - μ) ^ 2) + ∑ i, (y i - f i) ^ 2 := by
  intro y f μ
  have hf : f = 0 := by
    change noIntercept.toEuclideanLin.range.starProjection y = 0
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (noIntercept.toEuclideanLin.range).zero_mem
    · rintro w ⟨β, rfl⟩
      rw [sub_zero, noIntercept_apply, PiLp.inner_apply, Fin.sum_univ_two]
      change β 0 * 0 + (0 : ℝ) * 1 = 0
      simp
  rw [hf]
  simp only [μ, sampleMean_eq_sum_div, Fin.sum_univ_two, Fintype.card_fin]
  norm_num [y, PiLp.toLp_apply]

end MathlibExtTest.Probability.Statistics.LinearModel.TotalSumSquares
