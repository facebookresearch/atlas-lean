/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Basic.ExistsUnique

@[expose] public section

/-!
# Dynamic programming over well-founded dependencies

Generic dynamic programming over a well-founded dependency relation, following
the method of CLRS (*Introduction to Algorithms*, fourth edition, chapter 14): decompose a
problem into subproblems with explicit dependencies, then solve each
subproblem once from the solutions of its dependencies via a recurrence.

A `Problem S V` bundles the dependency function `deps`, a proof `wf` that the
induced dependency relation is well-founded, the recurrence `step` computing a
value from the values at its dependencies, and a per-subproblem `cost`.
`Problem.solution` is the canonical solution defined by well-founded
recursion, and `Problem.solution_eq` states that it satisfies the recurrence
at every subproblem.

Existence and uniqueness hold by construction: `Problem.eq_solution` shows any
function satisfying the recurrence everywhere equals `Problem.solution`, and
`Problem.existsUnique_solution` packages existence and uniqueness together.
Bottom-up and memoized evaluators, with their cost theorems, live in sibling
modules and are not developed here.

## Cost model

The field `cost x` is the charged evaluation cost of one transition at `x`, in
`TimeM` ticks. The evaluator theorems in sibling modules sum these charges
over the processed list occurrences (bottom-up) or the computed subproblems
(memoized, from the empty cache). See CLRS, fourth edition, chapter 14.
-/

namespace Cslib.Algorithms.Lean.DynamicProgramming

universe u v

variable {S : Type u} {V : Type v}

/-- `y` is a direct dependency of `x` when it appears in `x`'s dependency list. -/
def DependsOn (deps : S → List S) (y x : S) : Prop :=
  y ∈ deps x

/-- A dynamic-programming problem: finitely-branching explicit
dependencies, well-founded, a recurrence step, and a per-subproblem
evaluation cost. -/
structure Problem (S : Type u) (V : Type v) where
  deps : S → List S
  wf : WellFounded (DependsOn deps)
  step : (x : S) → ((y : S) → y ∈ deps x → V) → V
  cost : S → ℕ

namespace Problem

variable (P : Problem S V)

/-- Well-foundedness from a natural size measure: dependencies are smaller. -/
theorem wf_of_size {deps : S → List S} (size : S → ℕ)
    (h : ∀ x y, y ∈ deps x → size y < size x) :
    WellFounded (DependsOn deps) :=
  Subrelation.wf (r := fun a b : S => size a < size b) (fun {a b} hab => h b a hab)
    (InvImage.wf size Nat.lt_wfRel.wf)

/-- The unique solution of the recurrence, by well-founded recursion. -/
noncomputable def solution : S → V :=
  P.wf.fix fun x rec => P.step x fun y hy => rec y hy

/-- The solution satisfies the recurrence at every subproblem. -/
theorem solution_eq (x : S) :
    P.solution x = P.step x fun y _ => P.solution y :=
  WellFounded.fix_eq P.wf _ _

/-- Any function satisfying the recurrence equation everywhere is the solution. -/
theorem eq_solution {g : S → V}
    (hg : ∀ x, g x = P.step x fun y _ => g y) : g = P.solution := by
  funext x
  induction x using P.wf.induction with
  | _ x ih =>
    rw [hg x, P.solution_eq x]
    congr 1
    funext y hy
    exact ih y hy

/-- The recurrence has exactly one solution. -/
theorem existsUnique_solution :
    ∃! g : S → V, ∀ x, g x = P.step x fun y _ => g y :=
  ⟨P.solution, P.solution_eq, fun _ hg => P.eq_solution hg⟩

end Problem

end Cslib.Algorithms.Lean.DynamicProgramming
