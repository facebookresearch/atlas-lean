/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BrinThompsonGroup

/-! # Tests for the Brin–Thompson groups -/

namespace BrinThompsonTest

open BrinThompson

private def flip (firstOnly : Bool) (n : ℕ) : Cube n ≃ₜ Cube n where
  toFun x i k := if !firstOnly || k == 0 then !(x i k) else x i k
  invFun x i k := if !firstOnly || k == 0 then !(x i k) else x i k
  left_inv x := by
    funext i k
    by_cases h : !firstOnly || k == 0 <;> simp [h]
  right_inv x := by
    funext i k
    by_cases h : !firstOnly || k == 0 <;> simp [h]
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    split
    · exact (continuous_of_discreteTopology : Continuous Bool.not).comp
        ((continuous_apply k).comp (continuous_apply i))
    · exact (continuous_apply k).comp (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    split
    · exact (continuous_of_discreteTopology : Continuous Bool.not).comp
        ((continuous_apply k).comp (continuous_apply i))
    · exact (continuous_apply k).comp (continuous_apply i)

-- Flipping only the first bit in each coordinate is a genuine rank-two prefix replacement.
example : flip true 2 ∈ group 2 := by
  apply mem_group_iff.mpr
  intro x
  refine ⟨1, 1, ?_⟩
  intro y h
  refine ⟨?_, ?_⟩
  · intro i j hj
    change j < 1 at hj
    have e : j = 0 := by omega
    subst j
    exact congrArg Bool.not (h i 0 (Nat.zero_lt_succ 0))
  · intro i k
    change (if !true || (1 + k == 0) then !(y i (1 + k)) else y i (1 + k)) = _
    simp

-- A homeomorphism that complements the entire tail is not a prefix replacement in rank one.
example : flip false 1 ∉ thompsonV := by
  intro hf
  let z : Cube 1 := fun _ _ ↦ false
  obtain ⟨a, b, h⟩ := mem_group_iff.mp hf z
  have hx := (h z (fun _ _ _ ↦ rfl)).2 (0 : Fin 1) 0
  change true = false at hx
  cases hx

end BrinThompsonTest
