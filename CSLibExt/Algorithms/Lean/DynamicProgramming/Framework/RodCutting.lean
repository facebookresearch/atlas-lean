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
framework over rod lengths. The framework instance reproduces the
extended bottom-up revenue table.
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

abbrev table [AddCommMonoid α] [LinearOrder α] (prices : Vector α n) :
    Fin (n + 1) → α :=
  fun j => (extendedBottomUpCutRod prices).ret.1[j.val]

/-- The table entry for the empty rod is zero. -/
theorem table_zero [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (prices : Vector α n) : table prices 0 = 0 := by
  obtain ⟨c, hc⟩ := (extendedBottomUpCutRod_correct prices 0 (Nat.zero_le n)).1
  have h0 : (0 : Fin (n + 1)).val = 0 := by simp
  simp only [table, h0]
  exact hc.symm.trans (compositionRevenue_zero prices c)

/-- Every first-cut candidate is attained by a composition, so the
table bounds every candidate. -/
theorem candidate_le_table [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (prices : Vector α n) (j : Fin (n + 1)) (i : Fin j.val) :
    prices[i.val]'(by omega) + table prices ⟨j.val - (i.val + 1), by omega⟩
      ≤ table prices j := by
  have hcast : (i.val + 1) + (j.val - (i.val + 1)) = j.val := by omega
  obtain ⟨c, hc⟩ :=
    (extendedBottomUpCutRod_correct prices (j.val - (i.val + 1)) (by omega)).1
  dsimp only at hc
  have hub := (extendedBottomUpCutRod_correct prices j.val (by omega)).2
  have hle := hub (Set.mem_range_self
    (((Composition.single (i.val + 1) (by omega)).append c).cast hcast))
  rw [compositionRevenue_cast, compositionRevenue_append, compositionRevenue_single,
    hc] at hle
  simpa only [table, Nat.add_sub_cancel] using hle

/-- The framework instance reproduces the extended bottom-up revenue table. -/
theorem dpProblem_solution [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (prices : Vector α n) (j : Fin (n + 1)) :
    (dpProblem prices).solution j
      = (extendedBottomUpCutRod prices).ret.1[j.val] := by
  have heq : (fun x => table prices x) = (dpProblem prices).solution :=
    (dpProblem prices).eq_solution (g := fun x => table prices x) (fun x => by
      have hstep : (dpProblem prices).step x (fun y _ => table prices y) =
          (if h : x = 0 then (0 : α)
            else Finset.univ.sup'
              ⟨⟨0, by
                have hv : x.val ≠ 0 := by simpa using h
                omega⟩, Finset.mem_univ _⟩
              fun i : Fin x.val =>
                prices[i.val]'(by omega) +
                  table prices ⟨x.val - (i.val + 1), by omega⟩) := rfl
      by_cases hx : x = 0
      · subst hx
        rw [table_zero, hstep, dite_eq_left rfl]
      · rw [hstep, dite_eq_right hx]
        have hval : x.val ≠ 0 := by simpa using hx
        have hpos : 0 < x.val := Nat.pos_of_ne_zero hval
        have hjn : x.val ≤ n := Fin.is_le x
        apply le_antisymm
        · obtain ⟨i, -, hi, -⟩ :=
            extendedBottomUpCutRod_firstCut prices x.val hpos hjn
          have hmem : i ∈ Finset.univ := Finset.mem_univ i
          have hle := Finset.le_sup'
            (fun i : Fin x.val => prices[i.val]'(by omega) +
              table prices ⟨x.val - (i.val + 1), by omega⟩) hmem
          have hmain : table prices x =
              (fun i : Fin x.val => prices[i.val]'(by omega) +
                table prices ⟨x.val - (i.val + 1), by omega⟩) i := by
            show (extendedBottomUpCutRod prices).ret.1[x.val] =
              prices[i.val]'(by omega) +
                (extendedBottomUpCutRod prices).ret.1[x.val - (i.val + 1)]
            exact hi.symm
          rw [hmain]
          exact hle
        · refine Finset.sup'_le _ _ fun i _ => candidate_le_table prices x i)
  have h : table prices j = (dpProblem prices).solution j := congrFun heq j
  exact h.symm

/-- The framework solution for rod cutting is the greatest composition revenue. -/
theorem dpProblem_solution_isGreatest [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (prices : Vector α n) (j : Fin (n + 1)) :
    IsGreatest (Set.range fun parts : Composition j.val =>
        compositionRevenue prices parts (Fin.is_le j))
      ((dpProblem prices).solution j) := by
  rw [dpProblem_solution]
  exact extendedBottomUpCutRod_correct prices j.val (Fin.is_le j)

/-- At the full rod, the instance returns the bottom-up revenue. -/
theorem dpProblem_solution_last [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (prices : Vector α n) :
    (dpProblem prices).solution (Fin.last n) = (bottomUpCutRod prices).ret := by
  rw [dpProblem_solution]
  exact extendedBottomUpCutRod_revenue_eq prices

end Cslib.Algorithms.Lean.RodCutting
