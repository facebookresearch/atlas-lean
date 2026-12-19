/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Macro.DiscountedDynamicProgram
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.NormNum

/-! # Tests for infinite-horizon discounted dynamic programming -/

namespace DomainsTest.Economics.Macro.DiscountedDynamicProgram

open Domains.Economics.Macro Set
open MathlibExt.DiscountedSum (discountedValue)
open scoped BigOperators

private noncomputable def selfLoop : DiscountedDynamicProgram 1 := by
  classical
  exact {
    stateSpace := univ
    stateSpace_nonempty := ⟨0, mem_univ _⟩
    stateSpace_convex := convex_univ
    successors := fun x => {x}
    successors_nonempty := fun x => ⟨x, mem_singleton x⟩
    periodReturn := fun x y => if y = x then -3 else 17
    returnBound := 3
    abs_periodReturn_le := by
      intro x y hy
      rcases mem_singleton_iff.mp hy with rfl
      norm_num
    discount := 1 / 2
    discount_mem := by norm_num }

private theorem feasible_return (z : selfLoop.stateSpace) (x : selfLoop.feasiblePlans z) (t : ℕ) :
    selfLoop.periodReturn (x.val t) (x.val (t + 1)) = -3 := by
  classical
  have ht : x.val (t + 1) ∈ ({x.val t} : Set selfLoop.stateSpace) := x.property.2 t
  simp [selfLoop, mem_singleton_iff.mp ht]

-- The shared discounted stream objective is definitionally the sequential sum in the model.
example {d : ℕ} (P : DiscountedDynamicProgram d) (z : P.stateSpace) :
    P.value z =
      ⨆ x : P.feasiblePlans z, ∑' t, P.discount ^ t * P.periodReturn (x.val t) (x.val (t + 1)) :=
  rfl

-- The supremum over feasible plans can be negative; infeasible rewards above the bound do not
-- enter the series. With β = 1/2 and reward -3 per period the value equals the sharp lower bound.
example (z : selfLoop.stateSpace) : selfLoop.value z = -6 := by
  let : Nonempty (selfLoop.feasiblePlans z) :=
    (selfLoop.feasiblePlans_nonempty z).to_subtype
  unfold DiscountedDynamicProgram.value discountedValue
  simp_rw [feasible_return]
  rw [ciSup_const, tsum_mul_right, tsum_geometric_of_lt_one selfLoop.discount_mem.1.le
    selfLoop.discount_mem.2]
  norm_num [selfLoop]

example (x y : selfLoop.stateSpace) (h : y ≠ x) :
    selfLoop.returnBound < |selfLoop.periodReturn x y| := by
  classical
  change (3 : ℝ) < |if y = x then -3 else 17|
  norm_num [h]

end DomainsTest.Economics.Macro.DiscountedDynamicProgram
