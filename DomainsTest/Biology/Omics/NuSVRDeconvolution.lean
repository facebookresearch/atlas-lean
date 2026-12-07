/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.NuSVRDeconvolution
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Numerical and boundary tests for relative cell-type deconvolution -/

namespace DomainsTest.Biology.Omics.NuSVRDeconvolution

open Matrix Cslib.MachineLearning NuSVR Domains.Biology.Omics.NuSVRDeconvolution
open MathlibExt.Probability.FiniteProbability (sampleZScore sampleZScoreMatrix sampleZScore_const_mul
  sampleMean_eq_sum_div sampleVarUnbiased_eq_sum_div)

noncomputable section

private def raw : Matrix (Fin 3) (Fin 2) ℝ := !![9, 7; 10, 10; 11, 13]
private def increasing : Fin 3 → ℝ := ![4, 7, 10]
private def decreasing : Fin 3 → ℝ := ![10, 7, 4]
private def fit (t : ℝ) : Fit 2 := (![t / 5, 3 * t / 5], 0, 0)
private def witness : Multipliers 3 := (![0, 0, 1 / 5], ![1 / 5, 0, 0])

-- Matching primal and dual values (1/5) certify the two fits; neither uses a supplied solver.
private theorem optimum (X : Matrix (Fin 3) (Fin 2) ℝ) (y : Fin 3 → ℝ) (t ν : ℝ)
    (d : Multipliers 3) (hd : dualFeasible 4 ν d)
    (hg : reducedObjective X y 4 ν (fit t) = dualObjective X y d) :
    IsMinOn (reducedObjective X y 4 ν) {z | 0 ≤ z.2.2} (fit t) := by
  apply isMinOn_iff.mpr
  intro z hz
  exact hg.le.trans ((weak_duality (withSlacks_mem X y hz) hd).trans_eq
    (primalObjective_withSlacks X y 4 ν hz))

private theorem grid_lb {ν : ℝ} (hν : ν ∈ ([1 / 4, 1 / 2, 3 / 4] : List ℝ)) : 1 / 4 ≤ ν := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hν
  rcases hν with rfl | rfl | rfl <;> norm_num

-- Whole-matrix scaling gives 1:3, whereas per-column scaling would give 1:1 by symmetry.
example : deconvolve raw increasing 4 (by decide) (by norm_num) = some ![1 / 4, 3 / 4] := by
  rw [deconvolve_eq_selectFractions _ _ _ _ _ (fun _ ↦ fit 1)]
  · norm_num [selectFractions, List.filterMap_cons, List.argmin_cons, fit, fractions,
      Fin.sum_univ_two]
    funext k
    fin_cases k <;> norm_num
  · intro ν hν
    refine ⟨le_rfl, optimum _ _ _ _ witness ?_ ?_⟩
    · norm_num [dualFeasible, witness, Fin.forall_fin_succ, Fin.sum_univ_three, Set.mem_Icc]
      linarith [grid_lb hν]
    · norm_num [reducedObjective, dualObjective, dualWeight, penalty, tubeLoss, NuSVR.residual,
        Matrix.mulVec, Matrix.vecMul, dotProduct, fit, witness, raw, increasing,
        sampleZScoreMatrix, sampleZScore, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
        Function.uncurry, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

-- Reversing the response gives only negative slopes, so every candidate is discarded.
example : deconvolve raw decreasing 4 (by decide) (by norm_num) = none := by
  rw [deconvolve_eq_selectFractions _ _ _ _ _ (fun _ ↦ fit (-1))]
  · rw [selectFractions_eq_none_iff]
    norm_num [fit, Fin.forall_fin_two]
  · intro ν hν
    refine ⟨le_rfl, optimum _ _ _ _ (witness.2, witness.1) ?_ ?_⟩
    · norm_num [dualFeasible, witness, Fin.forall_fin_succ, Fin.sum_univ_three, Set.mem_Icc]
      linarith [grid_lb hν]
    · norm_num [reducedObjective, dualObjective, dualWeight, penalty, tubeLoss, NuSVR.residual,
        Matrix.mulVec, Matrix.vecMul, dotProduct, fit, witness, raw, decreasing,
        sampleZScoreMatrix, sampleZScore, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div,
        Function.uncurry, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

-- Nonconstant design with constant response, and constant design with nonconstant response.
example : deconvolve raw (fun _ ↦ 7) 4 (by decide) (by norm_num) = none :=
  deconvolve_eq_none_of_constant _ _ _ _ _ (Or.inl ⟨7, fun _ ↦ rfl⟩)

example : deconvolve (Matrix.of (fun (_ : Fin 3) (_ : Fin 2) ↦ 8)) increasing 4
    (by decide) (by norm_num) = none :=
  deconvolve_eq_none_of_constant _ _ _ _ _ (Or.inr ⟨8, fun _ _ ↦ rfl⟩)

-- A common positive change of signature units cannot affect either success or failure.
example {G K : ℕ} (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) {a C : ℝ}
    (ha : 0 < a) (hG : 0 < G) (hC : 0 < C) :
    deconvolve (a • B) m C hG hC = deconvolve B m C hG hC := by
  have hX : sampleZScoreMatrix (a • B) = sampleZScoreMatrix B := by
    ext g k
    exact congrFun (sampleZScore_const_mul (Function.uncurry B) ha) (g, k)
  simp only [deconvolve, hX]

end

end DomainsTest.Biology.Omics.NuSVRDeconvolution
