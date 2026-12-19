/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicParityHoldingVariance
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (k : ℕ) (p : 0<k) (g : Fin k → ℕ) (alive : ∀ i,0<g i) (sum : (∑ i,g i)=2*k) :
    (𝔼 x,(∑ i,(g i:ℝ)*cubeChi k (univ.filter (fun j : Fin k => j ≤ i)) x)^2)=4*k ↔
      ∀ i,g i=2 := by
  obtain ⟨_,_,_,all⟩ := cyclic_parity_holding_variance k (2*k) p (by omega)
  have opt := (all g ⟨alive,sum⟩).2
  have div : 2*k/k=2 := Nat.mul_div_cancel _ p
  have rem : 2*k%k=0 := by simp
  rw [div,rem] at opt
  norm_num at opt
  rw [mul_comm (k:ℝ) 4] at opt; constructor
  · intro h i; have each := opt.mp h; have lower j : 2≤g j := by rcases each j with e|e <;> omega
    have eq := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => lower j)).mp
      (show (∑ _ : Fin k,2)=∑ j,g j by simp [sum,Nat.mul_comm]) i (mem_univ i)
    exact eq.symm
  · exact fun h => opt.mpr (fun i => Or.inl (h i))
