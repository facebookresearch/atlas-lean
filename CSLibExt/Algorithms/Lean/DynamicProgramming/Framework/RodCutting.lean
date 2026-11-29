/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
public import CSLibExt.Algorithms.Lean.DynamicProgramming.RodCutting

@[expose] public section

/-!
# Rod cutting as a dynamic-programming instance

Rod cutting (CLRS §14.1) as an instance of the dynamic-programming
framework over rod lengths. The reproduction theorem against the
public revenue table is a separate module section, not developed
in this file.
-/

namespace Cslib.Algorithms.Lean.RodCutting

universe u

variable {n : ℕ} {α : Type u}

/-- Rod cutting as a dynamic-programming problem over rod lengths:
subproblem `j` depends on every shorter length, the step maximizes
price-plus-remainder over the first cut, and the cost of `j` is the
number of first-cut candidates. -/
def dpProblem [AddCommMonoid α] [LinearOrder α] (prices : Vector α n) :
    DynamicProgramming.Problem (Fin (n + 1)) α where
  deps j := (List.finRange j.val).map fun i => ⟨j.val - (i.val + 1), by omega⟩
  wf := DynamicProgramming.Problem.wf_of_size Fin.val (by
    intro x y hy
    simp only [List.mem_map, List.mem_finRange] at hy
    obtain ⟨i, _, rfl⟩ := hy
    simp only []
    omega)
  step j vals :=
    if h : j = 0 then 0
    else
      Finset.univ.sup'
        ⟨⟨0, by
          have hv : j.val ≠ 0 := by simpa using h
          omega⟩, Finset.mem_univ _⟩
        fun i : Fin j.val =>
        prices[i.val]'(by omega) +
          vals ⟨j.val - (i.val + 1), by omega⟩ (by
            simp only [List.mem_map, List.mem_finRange]
            exact ⟨i, trivial, Fin.ext (by simp)⟩)
  cost j := j.val

end Cslib.Algorithms.Lean.RodCutting
