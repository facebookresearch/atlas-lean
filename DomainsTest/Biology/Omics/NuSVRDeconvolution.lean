/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.NuSVRDeconvolution

/-! # Numerical and boundary tests for linear ν-SVR deconvolution -/

namespace DomainsTest.Biology.Omics.NuSVRDeconvolution

open Domains.Biology.Omics.NuSVRDeconvolution

noncomputable section

example : fractions (![-2, 1, 3] : Fin 3 → ℝ) = some ![0, 1 / 4, 3 / 4] := by
  norm_num [fractions, Fin.sum_univ_three, max_def]
  funext k
  fin_cases k <;> norm_num

example : fractions (![-2, 0] : Fin 2 → ℝ) = none := by
  rw [fractions_eq_none_iff, Fin.forall_fin_two]; norm_num

example : fractions (fun k : Fin 0 ↦ Fin.elim0 k) = none := by simp [fractions]

-- Negative rescaling is deliberately not an invariance.
example : fractions (fun _ : Fin 1 ↦ (-1 : ℝ)) ≠ fractions (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  norm_num [fractions, Fin.sum_univ_one, max_def]

-- Ignore the failed first fit and select the third, which reconstructs the mixture exactly.
example : selectFractions (G := 1) (K := 2) (fun _ ↦ ![0, 1]) (fun _ ↦ 1)
    (fun ν ↦ if ν = 1 / 4 then ![-1, 0] else if ν = 1 / 2 then ![1, 0] else ![0, 2]) =
      some ![0, 1] := by
  norm_num [selectFractions, better, Option.merge, reconstructionError,
    Cslib.MachineLearning.LeastSquares.rss_eq_sum, Matrix.mulVec, dotProduct, fractions,
    Fin.sum_univ_two, Fin.sum_univ_one, max_def]
  funext k
  fin_cases k <;> norm_num

open Cslib.MachineLearning.NuSVR

-- A positive control for the estimator itself: even without any supplied slopes a successful
-- fit must yield its one positive cell fraction, not the all-failed sentinel.
private def positiveDesign : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1, fun _ ↦ 1]
private def positiveResponse : Fin 2 → ℝ := ![-1, 1]

example : deconvolve positiveDesign positiveResponse 4 (by decide) (by norm_num) =
    some (fun _ ↦ 1) := by
  let x : Fit 1 := (fun _ ↦ 1, 0, 0)
  let d : Multipliers 2 := (![0, 1 / 2], ![1 / 2, 0])
  rw [deconvolve_eq_selectFractions _ _ _ _ _ (fun _ ↦ x)]
  · norm_num [x, selectFractions, better, Option.merge, fractions, Fin.sum_univ_one]
  · intro ν hν
    have hbound : 1 / 4 ≤ ν := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hν
      rcases hν with rfl | rfl | rfl <;> norm_num
    have hd : dualFeasible 4 ν d := by
      norm_num [dualFeasible, d, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]
      linarith
    have gap : reducedObjective positiveDesign positiveResponse 4 ν x =
        dualObjective positiveDesign positiveResponse d := by
      norm_num [positiveDesign, positiveResponse, x, d, reducedObjective, dualObjective, dualWeight,
        penalty, tubeLoss, Cslib.MachineLearning.NuSVR.residual, Fin.sum_univ_two, Fin.sum_univ_one]
    refine ⟨le_rfl, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    exact gap.le.trans ((weak_duality (withSlacks_mem _ _ hy) hd).trans_eq
      (primalObjective_withSlacks positiveDesign positiveResponse 4 ν hy))

-- Perfect anticorrelation gives a *negative* unconstrained slope, not a positive fraction.
-- The same signed dual witness certifies the fit for every candidate, including ν = 1/4
-- where its total multiplier budget is saturated.
private def design : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1, fun _ ↦ 1]
private def response : Fin 2 → ℝ := ![1, -1]
private def negativeFit : Fit 1 := (fun _ ↦ -1, 0, 0)

private theorem negativeFit_optimal {ν : ℝ} (hν : 1 / 4 ≤ ν) :
    IsMinOn (reducedObjective design response 4 ν) {x | 0 ≤ x.2.2} negativeFit := by
  let d : Multipliers 2 := (![1 / 2, 0], ![0, 1 / 2])
  have hd : dualFeasible 4 ν d := by
    norm_num [dualFeasible, d, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]
    linarith
  have gap : reducedObjective design response 4 ν negativeFit =
      dualObjective design response d := by
    norm_num [reducedObjective, dualObjective, dualWeight, penalty, tubeLoss,
      Cslib.MachineLearning.NuSVR.residual, design, response, negativeFit, d,
      Fin.sum_univ_two, Fin.sum_univ_one]
  apply isMinOn_iff.mpr
  intro y hy
  exact gap.le.trans ((weak_duality (withSlacks_mem design response hy) hd).trans_eq
    (primalObjective_withSlacks design response 4 ν hy))

example : deconvolve design response 4 (by decide) (by norm_num) = none := by
  rw [deconvolve_eq_selectFractions _ _ _ _ _ (fun _ ↦ negativeFit)]
  · rw [selectFractions_eq_none_iff]
    norm_num [negativeFit]
  · intro ν hν
    refine ⟨le_rfl, negativeFit_optimal ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl | rfl <;> norm_num

end

end DomainsTest.Biology.Omics.NuSVRDeconvolution
