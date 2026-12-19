/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EmpiricalEntropyMonotonicity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open InformationTheory MathlibExt.InformationTheory.MethodOfTypes Real Finset

-- The empirical frequency of a letter is its number of positions divided by the length.
private lemma empirical_seqType_eq' {A : Type*} [DecidableEq A] {n : ℕ} (w : Fin n → A) (a : A) :
    empirical (seqType w) a = (∑ i, if w i = a then (1:ℝ) else 0) / n := by
  rw [empirical, count_seqType, Fintype.card_subtype]
  simp [Finset.sum_boole]

private lemma negMulLog_half : negMulLog (1/2 : ℝ) = Real.log 2 / 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]
  ring

-- Fair bit: the expected entropy of three bits strictly exceeds log(2)/2, the exact
-- two-observation mean (one bit of entropy on the mixed words only).
example : Real.log 2 / 2 < expectedEmpiricalEntropy (fun _ : Bool => (1/2:ℝ)) 3 := by
  have h : expectedEmpiricalEntropy (fun _ : Bool => (1/2:ℝ)) 2 <
      expectedEmpiricalEntropy (fun _ : Bool => (1/2:ℝ)) 3 :=
    (empirical_entropy_monotonicity (fun _ : Bool => (1/2:ℝ))
      (by intro; norm_num) (by norm_num [Fintype.sum_bool])).2
      ⟨false,true,by decide,by norm_num,by norm_num⟩ (show 1 < 2 by decide)
  have m : expectedEmpiricalEntropy (fun _ : Bool => (1/2:ℝ)) 2 = Real.log 2 / 2 := by
    simp only [expectedEmpiricalEntropy, empirical_seqType_eq']
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,Fin.prod_univ_two,
      finTwoArrowEquiv_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num [negMulLog_half]
    ring
  exact m ▸ h

-- Support boundary: the law (1/2, 1/2, 0) on three letters, which lacks full support.
private noncomputable def halfHalfZero : Fin 3 → ℝ := ![1/2, 1/2, 0]

-- One observation always has empirical entropy zero.
example : expectedEmpiricalEntropy halfHalfZero 1 = 0 := by
  simp only [expectedEmpiricalEntropy, empirical_seqType_eq', Fin.sum_univ_one, Fin.prod_univ_one]
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  simp [Fin.sum_univ_three, halfHalfZero]

-- Two observations: only the two mixed words of the supported letters count, each with
-- weight 1/4 and entropy log 2.
example : expectedEmpiricalEntropy halfHalfZero 2 = Real.log 2 / 2 := by
  simp only [expectedEmpiricalEntropy, empirical_seqType_eq']
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_two,Fin.prod_univ_two,
    finTwoArrowEquiv_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one, halfHalfZero]
  norm_num [negMulLog_half]
  ring

example : 0 < Real.log 2 / 2 := by positivity

-- The strict clause applies without full support: the mean grows from one to two samples.
example : expectedEmpiricalEntropy halfHalfZero 1 < expectedEmpiricalEntropy halfHalfZero 2 :=
  (empirical_entropy_monotonicity halfHalfZero
    (by intro a; fin_cases a <;> norm_num [halfHalfZero])
    (by norm_num [halfHalfZero, Fin.sum_univ_three])).2
    ⟨0, 1, by decide, by norm_num [halfHalfZero], by norm_num [halfHalfZero]⟩
    (show 0 < 1 by decide)

-- Point mass (1, 0, 0): the weak clause applies, and both means are zero.
private noncomputable def pointMass : Fin 3 → ℝ := ![1, 0, 0]

example : expectedEmpiricalEntropy pointMass 1 ≤ expectedEmpiricalEntropy pointMass 2 :=
  (empirical_entropy_monotonicity pointMass
    (by intro a; fin_cases a <;> norm_num [pointMass])
    (by norm_num [pointMass, Fin.sum_univ_three])).1 (show 0 ≤ 1 by decide)

example : expectedEmpiricalEntropy pointMass 1 = 0 := by
  simp only [expectedEmpiricalEntropy, empirical_seqType_eq', Fin.sum_univ_one, Fin.prod_univ_one]
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  simp [Fin.sum_univ_three, pointMass]

example : expectedEmpiricalEntropy pointMass 2 = 0 := by
  simp only [expectedEmpiricalEntropy, empirical_seqType_eq']
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_two,Fin.prod_univ_two,
    finTwoArrowEquiv_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one, pointMass]
  norm_num
