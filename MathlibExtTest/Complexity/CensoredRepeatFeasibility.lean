/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CensoredRepeatFeasibility
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Recover the raw report formula from actual visit balance for the scan. From
-- label i the only continuing transitions go to a different newly drawn label.
example {I : Type*} [Fintype I] (p v : I → ℝ) (s : ℝ)
    (norm : ∑ i,p i=1) (balance : ∀ i,v i=p i+s*p i*((∑ j,v j)-v i)) :
    let d := fun i => p i*v i; let a := ∑ i,d i
    ∀ i,(1-s)*(1+s*p i)*d i=(1-s^2*a)*(p i)^2 := by
  intro d a; have sum := sum_congr rfl fun i (_ : i∈(univ:Finset I)) => balance i
  have e i : p i+s*p i*((∑ j,v j)-v i)=p i+(s*∑ j,v j)*p i-s*d i := by dsimp only [d]; ring
  simp_rw [e] at sum; rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,norm] at sum
  intro i; dsimp only [d,a] at *; linear_combination (1-s)*p i*balance i+s*(p i)^2*sum
