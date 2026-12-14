/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClosestString.Reduction

/-!
# Tests of the reduction of SAT to CLOSEST STRING

The dense formula `x₀`, the instance that the machines build for it, and the instance's
feasibility.
-/

open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.ClosestString

/-- The formula `x₀` in the dense encoding: `10` is a positive literal and `00` ends the clause. -/
abbrev w₀ : List Bool := [true, false, false, false]

theorem decodeCNF_w₀ : decodeCNF w₀ = [[some true]] := by decide

-- With `B = 4` bits the instance has the two constant rows, `2B + 2` rows with ones at one pair,
-- `B + 1` forced rows and one row for the clause, each of `4B + 4` bits, and radius `2B + 2`.
example : (csInstOf w₀).1.length = 2 + 10 + 5 + 1 := by decide

example : (csInstOf w₀).2 = 10 := by decide

example : ∀ s ∈ (csInstOf w₀).1, s.length = 20 := by decide

-- The row of the clause `x₀` has the bits of its slot, padding and the closing pair.
example : rowOf 1 [some true] = [true, false, true, false, false, false, false, true] := by decide

example : (csInstOf w₀).1.getLast? = some (rowOf 4 [some true]) := by decide

-- The machines build the instance of the reduction.
example : csInstOf w₀ = csInst 4 [[some true]] := by
  simpa [decodeCNF_w₀] using csInstOf_eq w₀

-- The satisfiable formula becomes a feasible instance.
example : ClosestStringFeasible (csInstOf w₀) := by
  rw [csInstOf_eq, feasible_csInst_iff _ _ (by decide)]
  exact ⟨[true], by
    intro C hC
    simp only [decodeCNF_w₀, List.mem_singleton] at hC
    subst hC
    exact ⟨0, true, rfl, rfl⟩⟩

-- A clause of the formula is read two bits at a time, and a clause ends at `00`.
example : decodeCNF [false, true, true, true, false, false] = [[none, some false]] := by decide
