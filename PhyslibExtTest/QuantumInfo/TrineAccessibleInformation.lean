/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.TrineAccessibleInformation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open QubitTrine Matrix HermitianMat Complex InformationTheory
open scoped Matrix ComplexOrder RealInnerProductSpace

namespace TrineAccessibleInformationExamples

private abbrev Q := Fin 2
private abbrev J := Fin 3

-- A decoder may include an outcome that is never seen. Adding a null effect preserves all
-- the nonzero joint probabilities and the exact optimal mutual information.
private def padded : POVM (Option J) Q where
  mats y := y.elim 0 antiTrine.mats
  nonneg y := by cases y with
    | none => exact le_rfl
    | some j => exact antiTrine.nonneg j
  normalized := by rw [Fintype.sum_option]; simpa using antiTrine.normalized

private lemma padded_entry (i : J) (y : Option J) : ((jointLaw padded) (i,y)).toReal =
    y.elim 0 (fun j ↦ if i = j then 0 else 1 / 6) := by
  change (ENNReal.ofReal ((padded.measure (MState.pure (ket i)) y : ℝ) / 3)).toReal = _
  rw [ENNReal.toReal_ofReal (div_nonneg Prob.zero_le_coe (by norm_num))]
  cases y with
  | none => change inner ℝ (0 : HermitianMat Q ℂ) _ / 3 = 0; simp
  | some j =>
    change (antiTrine.measure (MState.pure (ket i)) j : ℝ) / 3 = if i = j then 0 else 1 / 6
    rw [accessible_information.2.2]; split_ifs <;> norm_num

example : finiteMutualInformation (jointLaw padded) = Real.logb 2 3 - 1 := by
  have h := mutualInfo_eq_sum (jointLaw padded)
  rw [mutualInfo_eq_finiteMutualInformation] at h
  simp_rw [padded_entry] at h
  norm_num [Fin.sum_univ_three, Fintype.sum_option] at h
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  rw [Real.logb]; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; linarith

-- A projective Z readout distinguishes the first letter from the other two, but not
-- the second and third letters from each other. Its information is (log₂ 3)/2 − 1/3 bits.
private def zReadout : POVM Bool Q where
  mats b := if b then 1 - (MState.pure (ket 0)).M else (MState.pure (ket 0)).M
  nonneg b := by cases b with
    | false => exact (MState.pure (ket 0)).nonneg
    | true => exact sub_nonneg.mpr (MState.pure (ket 0)).le_one
  normalized := by rw [Fintype.sum_bool]; simp

private lemma z_entry (i : J) (b : Bool) : ((jointLaw zReadout) (i,b)).toReal =
    if b then (if i = 0 then 0 else 1/4) else (if i = 0 then 1/3 else 1/12) := by
  change (ENNReal.ofReal ((zReadout.measure (MState.pure (ket i)) b : ℝ) / 3)).toReal = _
  rw [ENNReal.toReal_ofReal (div_nonneg Prob.zero_le_coe (by norm_num))]
  change inner ℝ (zReadout.mats b) (MState.pure (ket i)).M / 3 = _
  cases b <;> rw [HermitianMat.inner_eq_re_trace] <;> fin_cases i <;>
    norm_num [zReadout, ket, Ket.apply, MState.pure_apply, Matrix.mul_apply, Matrix.trace,
      Matrix.one_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, map_ofNat] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

example : finiteMutualInformation (jointLaw zReadout) = Real.logb 2 3 / 2 - 1 / 3 := by
  have h := mutualInfo_eq_sum (jointLaw zReadout)
  rw [mutualInfo_eq_finiteMutualInformation] at h
  simp_rw [z_entry] at h
  norm_num [Fin.sum_univ_three, Fintype.sum_bool] at h
  rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num),
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num), Real.log_one] at h
  rw [Real.logb]; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; linarith

-- A genuinely complex, noisy measurement of Y has two full-rank effects. It sees no
-- information in this real ensemble, although the effects are not scalar multiples of I.
private def yKet : Ket Q := ⟨![(1/2 : ℂ) + I/2, -(1/2 : ℂ) + I/2], by
  norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]⟩

private def noisyY : POVM Bool Q where
  mats b := (1/4 : ℝ) • 1 + (1/2 : ℝ) •
    (if b then 1 - (MState.pure yKet).M else (MState.pure yKet).M)
  nonneg b := add_nonneg (smul_nonneg (by norm_num) zero_le_one)
    (smul_nonneg (by norm_num) (by cases b with
      | false => exact (MState.pure yKet).nonneg
      | true => exact sub_nonneg.mpr (MState.pure yKet).le_one))
  normalized := by rw [Fintype.sum_bool]; dsimp; module

example : finiteMutualInformation (jointLaw noisyY) = 0 := by
  have atom (i : J) (b : Bool) : ((jointLaw noisyY) (i,b)).toReal = 1/6 := by
    change (ENNReal.ofReal ((noisyY.measure (MState.pure (ket i)) b : ℝ) / 3)).toReal = _
    rw [ENNReal.toReal_ofReal (div_nonneg Prob.zero_le_coe (by norm_num))]
    change inner ℝ (noisyY.mats b) (MState.pure (ket i)).M / 3 = _
    rw [HermitianMat.inner_eq_re_trace]; cases b <;> fin_cases i <;>
      norm_num [noisyY, yKet, ket, Ket.apply, MState.pure_apply, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, map_ofNat] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h := mutualInfo_eq_sum (jointLaw noisyY)
  rw [mutualInfo_eq_finiteMutualInformation] at h; simp_rw [atom] at h
  norm_num [Fin.sum_univ_three, Fintype.sum_bool] at h
  exact h

end TrineAccessibleInformationExamples
