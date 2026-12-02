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
open MathlibExt.Probability.Causality (popMean popVar)

noncomputable section

example : fractions (![-2, 1, 3] : Fin 3 → ℝ) = some ![0, 1 / 4, 3 / 4] := by
  norm_num [fractions, Fin.sum_univ_three, max_def]
  funext k
  fin_cases k <;> norm_num

example : fractions (![-2, 0] : Fin 2 → ℝ) = none := by
  rw [fractions_eq_none_iff, Fin.forall_fin_two]; norm_num

example : fractions (fun k : Fin 0 ↦ Fin.elim0 k) = none := by simp [fractions]

-- Negative rescaling is not an invariance.
example : fractions (fun _ : Fin 1 ↦ (-1 : ℝ)) ≠ fractions (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  norm_num [fractions, Fin.sum_univ_one, max_def]

-- The first fit fails; the third, not the second, reconstructs the mixture exactly.
private def candidates (ν : ℝ) : Fin 2 → ℝ :=
  if ν = 1 / 4 then ![-1, 0] else if ν = 1 / 2 then ![1, 0] else ![0, 1]

example : selectFractions (LeastSquares.rss !![0, 1] ![1]) [1 / 4, 1 / 2, 3 / 4] candidates =
    some ![0, 1] := by
  norm_num [selectFractions, List.filterMap_cons, List.argmin_cons, candidates, fractions,
    LeastSquares.rss_eq_sum, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
  funext k
  fin_cases k <;> norm_num

-- Distinct successful candidates with equal RSS: the earlier successful ν wins.
example : selectFractions (LeastSquares.rss (0 : Matrix (Fin 1) (Fin 2) ℝ) ![1])
    [1 / 4, 1 / 2, 3 / 4] candidates = some ![1, 0] := by
  norm_num [selectFractions, List.filterMap_cons, List.argmin_cons, candidates, fractions,
    LeastSquares.rss_eq_sum, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
  funext k
  fin_cases k <;> norm_num

-- Six entries with mean 10 and sum of squared deviations 20: sample sd = 2, not √(20/6).
-- The two columns have different scales; per-column scaling would make them identical.
private def raw : Matrix (Fin 3) (Fin 2) ℝ := !![9, 7; 10, 10; 11, 13]
private def X : Matrix (Fin 3) (Fin 2) ℝ := !![-1/2, -3/2; 0, 0; 1/2, 3/2]
private def increasing : Fin 3 → ℝ := ![4, 7, 10]
private def decreasing : Fin 3 → ℝ := ![10, 7, 4]

private theorem standardized_design : sampleZScoreMatrix raw = X := by
  ext g k
  fin_cases g <;> fin_cases k <;>
    norm_num [sampleZScoreMatrix, sampleZScore, popMean, popVar, raw, X,
      Function.uncurry, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem standardized_increasing : sampleZScore increasing = ![-1, 0, 1] := by
  funext g
  fin_cases g <;> norm_num [sampleZScore, popMean, popVar, increasing, Fin.sum_univ_three]

private theorem standardized_decreasing : sampleZScore decreasing = ![1, 0, -1] := by
  funext g
  fin_cases g <;> norm_num [sampleZScore, popMean, popVar, decreasing, Fin.sum_univ_three]

-- The column means differ: a single global center preserves the between-column offset.
example : sampleZScoreMatrix (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 < 0 := by
  norm_num [sampleZScoreMatrix, sampleZScore, popMean, popVar, Function.uncurry,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private def fit (t : ℝ) : Fit 2 := (![t / 5, 3 * t / 5], 0, 0)
private def witness : Multipliers 3 := (![0, 0, 1 / 5], ![1 / 5, 0, 0])

-- Matching primal and dual values (1/5) certify the two fits; neither uses a supplied solver.
private theorem optimum (y : Fin 3 → ℝ) (t ν : ℝ) (d : Multipliers 3) (hd : dualFeasible 4 ν d)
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
    rw [standardized_design, standardized_increasing]
    refine ⟨le_rfl, optimum _ _ _ witness ?_ ?_⟩
    · norm_num [dualFeasible, witness, Fin.forall_fin_succ, Fin.sum_univ_three, Set.mem_Icc]
      linarith [grid_lb hν]
    · norm_num [reducedObjective, dualObjective, dualWeight, penalty, tubeLoss, NuSVR.residual,
        Matrix.mulVec, Matrix.vecMul, dotProduct, fit, X, witness, Fin.sum_univ_three,
        Fin.sum_univ_two]

-- Reversing the response gives only negative slopes, so every candidate is discarded.
example : deconvolve raw decreasing 4 (by decide) (by norm_num) = none := by
  rw [deconvolve_eq_selectFractions _ _ _ _ _ (fun _ ↦ fit (-1))]
  · rw [selectFractions_eq_none_iff]
    norm_num [fit, Fin.forall_fin_two]
  · intro ν hν
    rw [standardized_design, standardized_decreasing]
    refine ⟨le_rfl, optimum _ _ _ (witness.2, witness.1) ?_ ?_⟩
    · norm_num [dualFeasible, witness, Fin.forall_fin_succ, Fin.sum_univ_three, Set.mem_Icc]
      linarith [grid_lb hν]
    · norm_num [reducedObjective, dualObjective, dualWeight, penalty, tubeLoss, NuSVR.residual,
        Matrix.mulVec, Matrix.vecMul, dotProduct, fit, X, witness, Fin.sum_univ_three,
        Fin.sum_univ_two]

-- Nonconstant design with constant response, and constant design with nonconstant response.
example : deconvolve raw (fun _ ↦ 7) 4 (by decide) (by norm_num) = none :=
  deconvolve_eq_none_of_constant _ _ _ _ _ (Or.inl ⟨7, fun _ ↦ rfl⟩)

example : deconvolve (Matrix.of (fun (_ : Fin 3) (_ : Fin 2) ↦ 8)) increasing 4
    (by decide) (by norm_num) = none :=
  deconvolve_eq_none_of_constant _ _ _ _ _ (Or.inr ⟨8, fun _ _ ↦ rfl⟩)

-- A singleton has zero sample deviation, rather than an infinite or undefined z-score.
example (a : ℝ) : sampleZScore (fun _ : Fin 1 ↦ a) = 0 := by
  funext i
  simp [sampleZScore, popVar]

end

end DomainsTest.Biology.Omics.NuSVRDeconvolution
