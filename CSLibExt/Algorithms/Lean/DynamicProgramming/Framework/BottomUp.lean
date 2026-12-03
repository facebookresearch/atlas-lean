/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Bottom-up dynamic programming evaluation

Bottom-up evaluation along a dependency schedule (the CLRS chapter 14 bottom-up
method). A dependency schedule is a list in which every dependency of each
occurrence appears strictly earlier; repetitions are allowed and the empty list is a
schedule. A topological order is the special case of a duplicate-free schedule that
enumerates the intended subproblems.

Evaluation processes the list left to right and charges the transition cost once
per occurrence, so a repeated subproblem is charged again. From any initial table, it
returns the solution at every listed subproblem (`bottomUp_ret`), and its cost is the
sum of transition costs over the occurrences (`bottomUp_time`); over a duplicate-free
list covering a finite subproblem type it is the sum over all subproblems
(`bottomUp_time_univ`). The memoized evaluator is a sibling module, not claimed here.
-/

namespace Cslib.Algorithms.Lean.DynamicProgramming

universe u v

variable {S : Type u} {V : Type v}

namespace Problem

variable (P : Problem S V)

/-- **Dependency schedule.** A list in which every dependency of each occurrence
appears strictly earlier. Repetitions are allowed and the empty list is a schedule, so
this is weaker than a topological order, which is a duplicate-free schedule enumerating
the intended subproblems. -/
def IsDependencySchedule (deps : S → List S) (order : List S) : Prop :=
  ∀ l₁ x l₂, order = l₁ ++ x :: l₂ → ∀ y ∈ deps x, y ∈ l₁

/-- A dependency-closed list in which no entry depends on a later entry is a dependency
schedule. -/
theorem isDependencySchedule_of_pairwise {order : List S}
    (hclosed : ∀ x ∈ order, ∀ y ∈ P.deps x, y ∈ order)
    (hpw : order.Pairwise fun a b => b ∉ P.deps a) :
    IsDependencySchedule P.deps order := by
  intro l₁ x l₂ h y hy
  subst h
  have hmem : y ∈ l₁ ++ x :: l₂ := hclosed x (by simp) y hy
  rw [List.mem_append, List.mem_cons] at hmem
  rcases hmem with hmem | rfl | hmem
  · exact hmem
  · have hirr : ∀ a, ¬ DependsOn P.deps a a := by
      intro a
      induction a using P.wf.induction with
      | _ a ih => exact fun hxx => ih a hxx hxx
    exact absurd hy (hirr y)
  · rw [List.pairwise_append] at hpw
    obtain ⟨-, h2, -⟩ := hpw
    rw [List.pairwise_cons] at h2
    obtain ⟨hxb, -⟩ := h2
    exact absurd hy (hxb y hmem)

/-- Bottom-up evaluation: process the list left to right, charging `P.cost x` for each
occurrence of `x` and writing each computed value into the table. -/
def bottomUp [DecidableEq S] [Inhabited V] :
    List S → (S → Option V) → TimeM ℕ (S → Option V)
  | [], T => pure T
  | x :: xs, T => do
      TimeM.tick (P.cost x)
      bottomUp xs (Function.update T x (some (P.step x fun y _ => (T y).getD default)))

/-- Helper for `bottomUp_ret`: the final table is correct on `l₁ ++ l₂`
when the incoming table is already correct on `l₁`. -/
private theorem bottomUp_ret_aux [DecidableEq S] [Inhabited V]
    (l₁ l₂ : List S) (T : S → Option V)
    (h : IsDependencySchedule P.deps (l₁ ++ l₂))
    (hT : ∀ y ∈ l₁, T y = some (P.solution y)) :
    ∀ z ∈ l₁ ++ l₂, (P.bottomUp l₂ T).ret z = some (P.solution z) := by
  revert l₁ T h hT
  induction l₂ with
  | nil =>
      intro l₁ T h hT z hz
      rw [List.append_nil] at hz
      simp only [Problem.bottomUp, TimeM.ret_pure]
      exact hT z hz
  | cons x xs ih =>
      intro l₁ T h hT z hz
      have hwx : P.step x (fun y _ => (T y).getD default) = P.solution x := by
        rw [P.solution_eq x]
        congr 1
        funext y hy
        have hyT := hT y (h l₁ x xs rfl y hy)
        simp [hyT]
      have hT' : ∀ y ∈ l₁ ++ [x],
          Function.update T x (some (P.step x fun y _ => (T y).getD default)) y =
            some (P.solution y) := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          rw [Function.update_self]
          exact congrArg some hwx
        · rw [Function.update_of_ne hyx]
          apply hT y
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · exact hy
          · exact absurd hy hyx
      have heq : (l₁ ++ [x]) ++ xs = l₁ ++ x :: xs := by simp
      have h' : IsDependencySchedule P.deps ((l₁ ++ [x]) ++ xs) := by rwa [heq]
      have hmem : z ∈ (l₁ ++ [x]) ++ xs := by rwa [heq]
      have hfin := ih (l₁ ++ [x]) _ h' hT' z hmem
      simp only [Problem.bottomUp, TimeM.ret_bind]
      exact hfin

/-- Bottom-up evaluation along a dependency schedule, from any initial table, computes the
solution at every listed subproblem: each dependency of an occurrence is written earlier in
the same pass. -/
theorem bottomUp_ret [DecidableEq S] [Inhabited V] {order : List S}
    (h : IsDependencySchedule P.deps order) (T : S → Option V) :
    ∀ x ∈ order, (P.bottomUp order T).ret x = some (P.solution x) := by
  intro x hx
  exact P.bottomUp_ret_aux [] order T h (fun y hy => by simp at hy) x hx

/-- From any initial table, bottom-up evaluation costs exactly the sum of transition costs
over the occurrences of the list: a repeated subproblem is charged once per occurrence. No
schedule hypothesis is needed. -/
theorem bottomUp_time [DecidableEq S] [Inhabited V] (order : List S) (T : S → Option V) :
    (P.bottomUp order T).time = (order.map P.cost).sum := by
  induction order generalizing T with
  | nil =>
      simp [Problem.bottomUp]
  | cons x xs ih =>
      simp only [Problem.bottomUp, TimeM.time_bind, TimeM.time_tick, List.map_cons,
        List.sum_cons]
      rw [ih]

/-- Over a duplicate-free list covering a finite subproblem type, from any initial table,
the cost is the sum of transition costs over all subproblems. -/
theorem bottomUp_time_univ [DecidableEq S] [Inhabited V] [Fintype S] {order : List S}
    (hnd : order.Nodup) (hall : ∀ x, x ∈ order) (T : S → Option V) :
    (P.bottomUp order T).time = ∑ x, P.cost x := by
  have hfin : order.toFinset = Finset.univ := by
    ext x
    simp [hall x]
  rw [P.bottomUp_time, ← hfin]
  exact (List.sum_toFinset P.cost hnd).symm

end Problem

end Cslib.Algorithms.Lean.DynamicProgramming
