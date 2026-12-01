/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Insert

/-!
# Input-driven discrete-time systems

A deterministic system updates its state using the current input. A nondeterministic
system instead gives a set of possible successors; an empty set means that no step is
available. A trajectory uses a fixed input sequence, and an observation map can turn
its states into outputs. These definitions require no structure on the types.

Background: S. M. LaValle, [*Planning Algorithms*, §1.5](http://msl.cs.uiuc.edu/~lavalle/planning/node34.html).
-/

public section

universe u v w

namespace ControlTheory

/-- A deterministic discrete-time system on state type `X` with input type `U`. -/
structure DiscreteTimeSystem (X : Type u) (U : Type v) where
  /-- Update from the current state and input. -/
  update : X × U → X

/-- A nondeterministic system gives a set of possible successors for each state-input pair. -/
structure NondeterministicDiscreteTimeSystem (X : Type u) (U : Type v) where
  /-- Successors for the current state and input, possibly empty. -/
  post : X × U → Set X

variable {X : Type u} {U : Type v} {Y : Type w}

namespace NondeterministicDiscreteTimeSystem

/-- A trajectory starts at `x₀` and at each step takes an allowed successor for that input. -/
def IsTrajectory (S : NondeterministicDiscreteTimeSystem X U) (x₀ : X) (input : ℕ → U)
    (x : ℕ → X) : Prop :=
  x 0 = x₀ ∧ ∀ n, x (n + 1) ∈ S.post (x n, input n)

/-- Characterize an allowed trajectory by its initial state and every successor step. -/
theorem isTrajectory_iff (S : NondeterministicDiscreteTimeSystem X U) (x₀ : X) (input : ℕ → U)
    (x : ℕ → X) :
    S.IsTrajectory x₀ input x ↔ x 0 = x₀ ∧ ∀ n, x (n + 1) ∈ S.post (x n, input n) := by
  simp only [IsTrajectory]

end NondeterministicDiscreteTimeSystem

namespace DiscreteTimeSystem

variable (S : DiscreteTimeSystem X U)

/-- The state at each time, starting at `x₀` and updating with the input at the current time. -/
def trajectory (x₀ : X) (input : ℕ → U) : ℕ → X
  | 0 => x₀
  | n + 1 => S.update (trajectory x₀ input n, input n)

@[simp] theorem trajectory_zero (x₀ : X) (input : ℕ → U) : S.trajectory x₀ input 0 = x₀ := by
  simp only [trajectory]

/-- The successor state uses the input at the preceding time, not the next input. -/
theorem trajectory_succ (x₀ : X) (input : ℕ → U) (n : ℕ) :
    S.trajectory x₀ input (n + 1) = S.update (S.trajectory x₀ input n, input n) := by
  simp only [trajectory]

/-- The initial state and update recurrence uniquely determine the trajectory. -/
theorem eq_trajectory_of_recurrence (x₀ : X) (input : ℕ → U) {x : ℕ → X}
    (h₀ : x 0 = x₀) (hstep : ∀ n, x (n + 1) = S.update (x n, input n)) :
    x = S.trajectory x₀ input := by
  funext n
  induction n with
  | zero => simpa only [trajectory_zero] using h₀
  | succ n ih => rw [hstep n, trajectory_succ, ih]

/-- The optional observation map is applied to the state at each time. -/
def observations (observe : X → Y) (x₀ : X) (input : ℕ → U) : ℕ → Y :=
  fun n => observe (S.trajectory x₀ input n)

theorem observations_apply (observe : X → Y) (x₀ : X) (input : ℕ → U) (n : ℕ) :
    S.observations observe x₀ input n = observe (S.trajectory x₀ input n) := by
  simp only [observations]

/-- An autonomous step has a one-element input type and ignores its input. -/
def autonomous (step : X → X) : DiscreteTimeSystem X Unit :=
  ⟨fun xu => step xu.1⟩

@[simp] theorem autonomous_update (step : X → X) (x : X) (input : Unit) :
    (autonomous step).update (x, input) = step x := by
  simp only [autonomous]

/-- Regard a deterministic step as a successor set containing just the updated state. -/
def toNondeterministic : NondeterministicDiscreteTimeSystem X U :=
  ⟨fun xu => {S.update xu}⟩

@[simp] theorem toNondeterministic_post (xu : X × U) :
    S.toNondeterministic.post xu = {S.update xu} := by
  simp only [toNondeterministic]

/-- A singleton successor system has precisely the trajectory of the original system. -/
theorem toNondeterministic_isTrajectory_iff (x₀ : X) (input : ℕ → U) (x : ℕ → X) :
    S.toNondeterministic.IsTrajectory x₀ input x ↔ x = S.trajectory x₀ input := by
  simp only [NondeterministicDiscreteTimeSystem.isTrajectory_iff, toNondeterministic_post,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h₀, hstep⟩
    exact S.eq_trajectory_of_recurrence x₀ input h₀ hstep
  · rintro rfl
    exact ⟨S.trajectory_zero x₀ input, S.trajectory_succ x₀ input⟩

end DiscreteTimeSystem
end ControlTheory
