/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.FiniteFiberPeriodLift

open Function

private def rotate (x : Bool × Bool) : Bool × Bool := (!x.1, if x.1 then !x.2 else x.2)

private def unrotate (x : Bool × Bool) : Bool × Bool := (!x.1, if x.1 then x.2 else !x.2)

private theorem rotateProjects : Semiconj (Prod.fst : Bool × Bool → Bool) rotate Bool.not :=
  fun _ ↦ rfl

private theorem rotate_inj : Injective rotate := by
  have left : LeftInverse unrotate rotate := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  exact left.injective

private def fiber : Finset (Bool × Bool) := {(false, false), (false, true)}

private theorem covers (z : Bool × Bool) (hz : z.1 = false) : z ∈ fiber := by
  rcases z with ⟨a, b⟩
  change a = false at hz
  subst a
  cases b <;> simp [fiber]

private theorem targetReturns : IsPeriodicPt Bool.not 2 false := rfl

-- The target comes back after two steps; its lift needs four.
example : ¬ IsPeriodicPt rotate 2 (false, false) := by
  change (false, true) ≠ (false, false)
  decide

example : IsPeriodicPt rotate 4 (false, false) := rfl

example : ∃ r : ℕ, 0 < r ∧ r ≤ 2 ∧ IsPeriodicPt rotate (2 * r) (false, false) := by
  have result := rotateProjects.exists_period_multiple_of_injective_of_finiteFiberCover
    rotate_inj targetReturns (x := (false, false)) rfl fiber covers
  have size : fiber.card = 2 := by decide
  rwa [size] at result

example : ∃ i : ℕ, i < 2 ∧ (rotate^[2 * i] (false, false)).1 = false ∧
    rotate^[2 * i] (false, false) ∈ periodicPts rotate := by
  have result := rotateProjects.exists_periodic_lift_of_finiteFiberCover
    (by decide) targetReturns (x := (false, false)) rfl fiber covers
  have size : fiber.card = 2 := by decide
  rwa [size] at result
