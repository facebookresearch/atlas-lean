/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.BottomUp
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Memoized
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.RodCutting
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.BottomUp
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Memoized
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.RodCutting
import Mathlib.Tactic

@[expose] public section

namespace CslibTest

#check Cslib.Algorithms.Lean.DynamicProgramming.DependsOn
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.wf_of_size
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.solution
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.solution_eq
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.eq_solution
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.existsUnique_solution
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.IsDependencySchedule
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.bottomUp
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.bottomUp_ret
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.bottomUp_time
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.bottomUp_time_univ
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.isDependencySchedule_of_pairwise
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.scanDeps
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.memo
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.CacheValid
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.memo_valid
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.memo_ret
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.reach
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.mem_reach
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.memo_computed
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.notMem_reach_of_mem_deps
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.memo_time
#check Cslib.Algorithms.Lean.RodCutting.dpProblem
#check Cslib.Algorithms.Lean.RodCutting.dpProblem_solution
#check Cslib.Algorithms.Lean.RodCutting.dpProblem_solution_isGreatest
#check Cslib.Algorithms.Lean.RodCutting.dpProblem_solution_last
#check Cslib.Algorithms.Lean.RodCutting.dpProblem_bottomUp_time
#check Cslib.Algorithms.Lean.RodCutting.dpProblem_memo_time

def deps3 (x : Fin 3) : List (Fin 3) :=
  if _ : x.val = 0 then [] else [⟨x.val - 1, by have hx := x.isLt; omega⟩]

def step3 (x : Fin 3) (f : (y : Fin 3) → y ∈ deps3 x → ℕ) : ℕ :=
  if h : x.val = 0 then 0
  else f ⟨x.val - 1, by have hx := x.isLt; omega⟩ (by unfold deps3; simp [h]) + 1

def P3 : Cslib.Algorithms.Lean.DynamicProgramming.Problem (Fin 3) ℕ where
  deps := deps3
  wf :=
    Cslib.Algorithms.Lean.DynamicProgramming.Problem.wf_of_size (deps := deps3)
      Fin.val (fun x y hy => by
        unfold deps3 at hy
        by_cases hx : x.val = 0
        · simp [hx] at hy
        · simp [hx] at hy
          subst hy
          have h3 := x.isLt
          show x.val - 1 < x.val
          omega)
  step := step3
  cost := fun _ => 1

example : ∀ j, P3.solution j = j.val := by
  have h : (fun j : Fin 3 => j.val) = P3.solution :=
    P3.eq_solution (g := fun j : Fin 3 => j.val) (fun x => by fin_cases x <;> decide)
  intro j
  rw [← h]

/-- The chain order for `P3`. -/
def order3 : List (Fin 3) := [0, 1, 2]

/-- The chain order is a dependency schedule for `P3`. -/
theorem order3_isDependencySchedule :
    Cslib.Algorithms.Lean.DynamicProgramming.Problem.IsDependencySchedule P3.deps order3 :=
  P3.isDependencySchedule_of_pairwise (order := order3) (by decide) (by decide)

example : (P3.bottomUp order3 fun _ => none).ret 2 = some 2 ∧
    (P3.bottomUp order3 fun _ => none).time = 3 := by
  have hsol : ∀ j, P3.solution j = j.val := by
    have h : (fun j : Fin 3 => j.val) = P3.solution :=
      P3.eq_solution (g := fun j : Fin 3 => j.val) (fun x => by fin_cases x <;> decide)
    intro j
    rw [← h]
  constructor
  · have h := P3.bottomUp_ret (order := order3) order3_isDependencySchedule (fun _ => none) 2
      (by decide)
    rw [hsol 2] at h
    exact h
  · rw [P3.bottomUp_time]
    decide

example : (P3.memo 2 fun _ => none).ret.1 = 2 := by
  have hsol : ∀ j, P3.solution j = j.val := by
    have h : (fun j : Fin 3 => j.val) = P3.solution :=
      P3.eq_solution (g := fun j : Fin 3 => j.val) (fun x => by fin_cases x <;> decide)
    intro j
    rw [← h]
  have h := P3.memo_ret 2 (C := fun _ => none) (fun x v hx => by simp at hx)
  rw [hsol 2] at h
  exact h

example : (P3.memo 2 fun _ => none).time = ∑ y ∈ P3.reach 2, P3.cost y :=
  P3.memo_time 2

/-- A one-way problem: `true` depends on `false`, not conversely. -/
def POneWay : Cslib.Algorithms.Lean.DynamicProgramming.Problem Bool ℕ where
  deps b := if b then [false] else []
  wf := Cslib.Algorithms.Lean.DynamicProgramming.Problem.wf_of_size
    (fun b => if b then 1 else 0) (by decide)
  step _ _ := 0
  cost _ := 1

example : (POneWay.memo false fun _ => none).time = 1 := by
  rw [POneWay.memo_time]
  have h : POneWay.reach false = {false} := by
    ext y
    simp only [Cslib.Algorithms.Lean.DynamicProgramming.Problem.mem_reach,
      Finset.mem_singleton]
    cases y with
    | false => exact ⟨fun _ => rfl, fun _ => Relation.ReflTransGen.refl⟩
    | true =>
      have hall : ∀ b : Bool, b ∉ POneWay.deps false := by decide
      refine ⟨fun h => ?_, fun h => by cases h⟩
      cases h with
      | tail _ hstep => exact absurd hstep (hall _)
  rw [h]
  simp [POneWay]

/-- Dependencies of a diamond with an extra isolated vertex, on `Fin 5`: `d = 3` depends on
`b = 1` and `c = 2`, which both depend on `a = 0`; `e = 4` is not reachable from `d`. -/
def diamondDeps : Fin 5 → List (Fin 5) := ![[], [0], [0], [1, 2], []]

/-- Size measure for `diamondDeps`: dependencies are strictly smaller. -/
def diamondSize : Fin 5 → ℕ := ![0, 1, 1, 2, 0]

/-- The diamond problem. Costs `a, b, c, d, e = 1, 2, 4, 8, 16` are distinct powers of two,
so a total in which each subproblem is charged at most once identifies the charged
subproblems. Each value is one plus the sum of the dependency values. -/
def PDiamond : Cslib.Algorithms.Lean.DynamicProgramming.Problem (Fin 5) ℕ where
  deps := diamondDeps
  wf := Cslib.Algorithms.Lean.DynamicProgramming.Problem.wf_of_size diamondSize (by decide)
  step x vals := ((diamondDeps x).attach.map fun y => vals y.1 y.2).sum + 1
  cost := ![1, 2, 4, 8, 16]

-- Memoized evaluation of `d` from the empty cache, computed directly (not through `memo_time`
-- or `memo_computed`): the shared dependency `a` is computed once, so the cost is
-- `1 + 2 + 4 + 8 = 15` (charging `a` twice would give `16`), the cache holds exactly
-- `a, b, c, d` (not `e`), and the value is `5`.
#guard (PDiamond.memo 3 fun _ => none).time == 15
#guard (List.finRange 5).filter (fun y => ((PDiamond.memo 3 fun _ => none).ret.2 y).isSome) ==
  [0, 1, 2, 3]
#guard (PDiamond.memo 3 fun _ => none).ret.1 == 5

/-- A repeated occurrence: `[false, true, false]` is a dependency schedule for `POneWay`,
though not a topological order. -/
theorem oneWay_repeat_schedule :
    Cslib.Algorithms.Lean.DynamicProgramming.Problem.IsDependencySchedule POneWay.deps
      [false, true, false] := by
  intro l₁ x l₂ h y hy
  rcases l₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
  · obtain ⟨rfl, -⟩ := h
    simp [POneWay] at hy
  · obtain ⟨rfl, rfl, -⟩ := h
    simp only [POneWay, ite_true, List.mem_singleton] at hy
    simp [hy]
  · obtain ⟨rfl, rfl, rfl, -⟩ := h
    simp [POneWay] at hy
  · obtain ⟨-, -, -, h⟩ := h
    simp at h

-- Bottom-up evaluation charges per occurrence: three units for two distinct subproblems.
example : (POneWay.bottomUp [false, true, false] fun _ => none).time = 3 := by
  rw [POneWay.bottomUp_time]
  rfl

example : (POneWay.bottomUp [false, true, false] fun _ => none).ret true =
    some (POneWay.solution true) :=
  POneWay.bottomUp_ret oneWay_repeat_schedule (fun _ => none) true (by decide)

-- The empty list is a dependency schedule for any problem.
example :
    Cslib.Algorithms.Lean.DynamicProgramming.Problem.IsDependencySchedule POneWay.deps [] := by
  intro l₁ x l₂ h
  simp at h

/-- The empty problem: no subproblems at all. -/
def PEmpty : Cslib.Algorithms.Lean.DynamicProgramming.Problem Empty ℕ where
  deps := fun x => x.elim
  wf := wellFounded_of_isEmpty _
  step := fun x _ => x.elim
  cost := fun _ => 0

example : (PEmpty.bottomUp [] fun _ => none).time = 0 := by
  simp [PEmpty.bottomUp_time]

example : ¬ WellFounded
    (Cslib.Algorithms.Lean.DynamicProgramming.DependsOn
      fun b : Bool => [!b]) := by
  intro h
  exact WellFounded.asymmetric (h := h) true false
    (by show (true : Bool) ∈ [!false]; decide)
    (by show (false : Bool) ∈ [!true]; decide)

/-- CLRS rod-cutting prices. -/
def clrsPrices : Vector ℕ 10 := #v[1, 5, 8, 9, 10, 17, 17, 20, 24, 30]

example : (Cslib.Algorithms.Lean.RodCutting.dpProblem clrsPrices).solution
    (Fin.last 10) = (Cslib.Algorithms.Lean.RodCutting.bottomUpCutRod clrsPrices).ret :=
  Cslib.Algorithms.Lean.RodCutting.dpProblem_solution_last _

-- The instance itself gives the CLRS optimal revenue `30` for the full rod: its solution
-- (computable well-founded recursion), memoized evaluation from the empty cache, and
-- bottom-up evaluation in increasing order of length.
#guard (Cslib.Algorithms.Lean.RodCutting.dpProblem clrsPrices).solution (Fin.last 10) == 30
#guard ((Cslib.Algorithms.Lean.RodCutting.dpProblem clrsPrices).memo
  (Fin.last 10) fun _ => none).ret.1 == 30
#guard ((Cslib.Algorithms.Lean.RodCutting.dpProblem clrsPrices).bottomUp
  (List.finRange 11) fun _ => none).ret (Fin.last 10) == some 30

example : ((Cslib.Algorithms.Lean.RodCutting.dpProblem clrsPrices).memo
    (Fin.last 10) fun _ => none).time = 55 := by
  rw [Cslib.Algorithms.Lean.RodCutting.dpProblem_memo_time,
    Cslib.Algorithms.Lean.RodCutting.bottomUpCutRod_time]

end CslibTest
