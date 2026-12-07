/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExtTest.CategoryTheory.Bicategory.Interchange.Profile
import MathlibExtTest.CategoryTheory.Bicategory.Normalize.InterchangeProfileTests
import MathlibExtTest.CategoryTheory.Bicategory.Normalize.BlocksAuditReglueImportIntegrity

/-!
# Complete profiling-program clients on the functional normalization child

Both the full 975-line original profiling program and its whole 375-line
test module are imported. The functional parent's complete client is also
imported. These cases retain real goal endpoints, multi-step windows,
coherence fillers, zero bounds, and timed result data. Millisecond values
are deliberately not asserted, and profiling does not prove equations.
-/

namespace MathlibExtTest.CategoryTheory.Bicategory.Normalize.InterchangeProfileImportIntegrity

open CategoryTheory Bicategory
open Lean Meta Elab Tactic

universe w v u
variable {B : Type u} [Bicategory.{w, v} B]

-- The current goal's original endpoints are the profiling context endpoints.
example {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  run_tac
    let goal ← getMainGoal
    let target ← goal.getType
    let (ctx, lhs, _) ← CategoryTheory.Normalize.goalCtx
    let some ty ← CategoryTheory.Interchange.homApp lhs |
      throwError "profile client: actual left side was not a two-cell"
    unless ctx.wStart == ty.getArg! 2 && ctx.wStop == ty.getArg! 3 do
      throwError "profile client: original endpoint context changed"
    let _ ← CategoryTheory.Normalize.timed (pure (ctx.w0.size, 17))
    unless (← getMainGoal) == goal && (← goal.getType) == target do
      throwError "profile client: context or timing observation changed the goal"
  interchange'

-- The result, rather than its elapsed duration, is part of timed's contract.
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let (result, _) ← CategoryTheory.Normalize.timed (pure (23, "retained"))
    unless result == (23, "retained") do
      throwError "profile client: timing wrapper changed the action's result"
  rfl

-- Coherence fillers remain in spineFull even when the block-only spine drops them.
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    𝟙 f ⊗≫ η ⊗≫ 𝟙 g = η := by
  run_tac
    let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "profile client: expected equation"
    unless (CategoryTheory.Normalize.spineFull lhs).size >
        (CategoryTheory.Normalize.spine lhs).size do
      throwError "profile client: coherence fillers were erased from the full spine"
  bicategory

-- Two real moves in a three-strand permutation retain both sides of every window.
example {a b c d : B} {f g : a ⟶ b} {h i : b ⟶ c} {j k : c ⟶ d}
    (η : f ⟶ g) (θ : h ⟶ i) (ζ : j ⟶ k) :
    𝟙 (f ≫ h ≫ j) ⊗≫ (f ≫ h) ◁ ζ ⊗≫ f ◁ (θ ▷ k) ⊗≫ η ▷ (i ≫ k) ⊗≫
        𝟙 (g ≫ i ≫ k) =
      𝟙 (f ≫ h ≫ j) ⊗≫ η ▷ (h ≫ j) ⊗≫ g ◁ (θ ▷ j) ⊗≫ (g ≫ i) ◁ ζ ⊗≫
        𝟙 (g ≫ i ≫ k) := by
  run_tac
    let goal ← getMainGoal
    let original ← goal.getType
    let zero ← CategoryTheory.Normalize.walkSteps 0
    unless zero.isEmpty do
      throwError "profile client: zero walk exposed a move"
    let states ← CategoryTheory.Normalize.walkSteps 2
    unless states.size == 2 do
      throwError "profile client: the two-move prefix was not retained"
    for (_, cur, target) in states do
      let (pre, left, right, post) ← CategoryTheory.Normalize.windowOf cur target
      let curSpine := CategoryTheory.Normalize.compSpine
        (← CategoryTheory.Normalize.unfoldBicat cur)
      let targetSpine := CategoryTheory.Normalize.compSpine
        (← CategoryTheory.Normalize.unfoldBicat target)
      unless pre ++ left ++ post == curSpine do
        throwError "profile client: window lost the actual current term"
      unless pre ++ right ++ post == targetSpine do
        throwError "profile client: window lost the actual target term"
    unless (← getMainGoal) == goal && (← goal.getType) == original do
      throwError "profile client: observational walk assigned the original goal"
  interchange'

example {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_window_sample 0 0
  interchange'

-- Identical terms have an empty differing window, without indexing either side.
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let some (_, lhs, _) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "profile client: expected equation"
    let (_, left, right, _) ← CategoryTheory.Normalize.windowOf lhs lhs
    unless left.isEmpty && right.isEmpty do
      throwError "profile client: identical inputs created a differing window"
    let (_, target) ← CategoryTheory.Normalize.endpoints lhs
    let folded ← CategoryTheory.Normalize.foldComp #[] target
    let some ty ← CategoryTheory.Interchange.homApp folded |
      throwError "profile client: empty fold did not return a two-cell"
    unless ty.getArg! 2 == target && ty.getArg! 3 == target do
      throwError "profile client: empty fold did not retain its specified endpoint"
  rfl

-- A diagnostic synthetic proof leaves the actual goal live.
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let goal ← getMainGoal
    let target ← goal.getType
    let result ← CategoryTheory.Normalize.tryDischarge target (← `(tactic| rfl))
    unless result.isSome do
      throwError "profile client: self-equation did not admit a synthetic certificate"
    unless !(← goal.isAssigned) && (← goal.getType) == target do
      throwError "profile client: synthetic diagnostic assigned the actual goal"
  rfl


-- Erasing a refl coherence filler makes the visible spines equal, but not association-only.
example {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    η ⊗≫ θ = η ≫ θ := by
  run_tac
    let some (_, lhs, rhs) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "profile client: expected filler counterexample"
    unless CategoryTheory.Normalize.spine lhs == CategoryTheory.Normalize.spine rhs do
      throwError "profile client: expected the filler-dropping witness"
    let grade ← CategoryTheory.Normalize.gradeH1 lhs rhs
    match grade with
    | .assocOnly =>
        throwError "profile client: erased filler falsely certified association-only discharge"
    | _ => pure ()
  exact bicategoricalComp_refl η θ

-- A genuine association-only obligation is certified by the actual synthetic discharge.
example {a b : B} {f g h i : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (φ : h ⟶ i) :
    (η ≫ θ) ≫ φ = η ≫ θ ≫ φ := by
  run_tac
    let some (_, lhs, rhs) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "profile client: expected association-only obligation"
    let grade ← CategoryTheory.Normalize.gradeH1 lhs rhs
    match grade with
    | .assocOnly => pure ()
    | _ => throwError "profile client: actual association-only proof was not classified"
  exact Category.assoc η θ φ

example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η = η := by
  run_tac
    let some (_, lhs, rhs) := (← whnfR (← (← getMainGoal).getType)).eq? |
      throwError "profile client: expected self-equation"
    let grade ← CategoryTheory.Normalize.gradeH1 lhs rhs
    match grade with
    | .syntactic => pure ()
    | _ => throwError "profile client: syntactically identical pair was not retained"
  rfl
end MathlibExtTest.CategoryTheory.Bicategory.Normalize.InterchangeProfileImportIntegrity
