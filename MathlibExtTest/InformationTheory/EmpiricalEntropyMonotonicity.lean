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

open InformationTheory Real Finset

-- The expected entropy of three fair bits already strictly exceeds log(2)/2,
-- the exact two-observation mean (one bit of entropy on the mixed words only).
example : Real.log 2 / 2 <
    ∑ w : Fin 3 → Bool, (∏ _i : Fin 3, (1/2:ℝ)) * ∑ a : Bool, negMulLog
      ((∑ i, if w i=a then (1:ℝ) else 0)/3) := by
  let E := fun n : ℕ => ∑ w : Fin n → Bool, (∏ _i : Fin n, (1/2:ℝ)) *
    ∑ a : Bool, negMulLog ((∑ i, if w i=a then (1:ℝ) else 0)/(n:ℝ))
  have h : E 2 < E 3 := (empirical_entropy_monotonicity (fun _ : Bool => (1/2:ℝ))
    (by intro; norm_num) (by norm_num [Fintype.sum_bool])).2
    ⟨false,true,by decide,by norm_num,by norm_num⟩ (show 1 < 2 by decide)
  have m : E 2 = Real.log 2 / 2 := by
    dsimp only [E];rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,Fin.prod_univ_two,
      finTwoArrowEquiv_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num [Real.negMulLog]
    rw [Real.log_div (by norm_num) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
    ring
  exact m ▸ h
