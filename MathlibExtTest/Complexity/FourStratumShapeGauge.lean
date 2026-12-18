/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourStratumShapeGauge
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let w : Fin 2 → ℝ := ![1,2]; let a : Fin 2 → ℝ := ![1,3]; let t : Fin 2 → ℝ := ![1/8,1/4]
    let T : Fin 2 → ℝ := ![1/4,1/2]
    let raw := fun (w a t : Fin 2 → ℝ) (k : ℕ) l => w l*(∏ b∈range k,(a l+b)*t l/(b+1))
    let H := fun w a t k l => raw w a t k l/(∑ i,raw w a t k i)
    t≠T ∧ ∀ k≤3,H w a t k=H w a T k := by
  intro w a t T raw H
  have z := four_stratum_shape_gauge w a t w a T (by intro i; fin_cases i <;> norm_num [w])
    (by intro i; fin_cases i <;> norm_num [a]) (by intro i; fin_cases i <;> norm_num [t])
    (by intro i; fin_cases i <;> norm_num [w]) (by intro i; fin_cases i <;> norm_num [a])
    (by intro i; fin_cases i <;> norm_num [T]) 0 1 (by norm_num [a])
  refine ⟨fun e => ?_,z.mpr ⟨rfl,⟨2,by norm_num,?_⟩,1,by norm_num,fun _ => (one_mul _).symm⟩⟩
  · have v := congrFun e 0; norm_num [T,t] at v
  · intro i; fin_cases i <;> norm_num [T,t]
