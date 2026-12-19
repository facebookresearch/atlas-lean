/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Observation equivalence for discrete-time systems

Two states are equivalent if their initial observations agree and every common input stream
produces the same observations. This is the greatest relation that agrees on current
observations and is preserved by each common update. The initial observation is included
explicitly so the definition still distinguishes states when the input type is empty.
-/

@[expose] public section

namespace ControlTheory

variable {X U O : Type*}

/-- Two states have the same initial observation and the same output stream for every
common input stream. The initial condition is useful even when no input stream exists. -/
def ObservationEquivalent (S : Cslib.FLTS X U) (observe : X → O) (x y : X) : Prop :=
  observe x = observe y ∧ ∀ input : ℕ → U,
    observations S observe x input = observations S observe y input

private def prependInput (u : U) (input : ℕ → U) : ℕ → U
  | 0 => u
  | n + 1 => input n

private theorem trajectory_prepend_succ (S : Cslib.FLTS X U) (x : X) (u : U)
    (input : ℕ → U) (n : ℕ) :
    trajectory S x (prependInput u input) (n + 1) = trajectory S (S.tr x u) input n := by
  have h : (fun k => trajectory S x (prependInput u input) (k + 1)) =
      trajectory S (S.tr x u) input := by
    apply eq_trajectory_of_recurrence
    · simp only [trajectory_succ, trajectory_zero, prependInput]
    · intro k
      exact trajectory_succ S x (prependInput u input) (k + 1)
  exact congrFun h n

/-- Observation equivalence is an equivalence relation on the states. -/
theorem observationEquivalent_equivalence (S : Cslib.FLTS X U) (observe : X → O) :
    Equivalence (ObservationEquivalent S observe) := by
  refine ⟨fun _ => ⟨rfl, fun _ => rfl⟩, ?_, ?_⟩
  · intro x y h
    exact ⟨h.1.symm, fun input => (h.2 input).symm⟩
  · intro x y z hxy hyz
    exact ⟨hxy.1.trans hyz.1, fun input => (hxy.2 input).trans (hyz.2 input)⟩

/-- Applying the same input to observation-equivalent states preserves equivalence. -/
theorem ObservationEquivalent.step {S : Cslib.FLTS X U} {observe : X → O} {x y : X}
    (h : ObservationEquivalent S observe x y) (u : U) :
    ObservationEquivalent S observe (S.tr x u) (S.tr y u) := by
  have tail (input : ℕ → U) (n : ℕ) :
      observe (trajectory S (S.tr x u) input n) =
        observe (trajectory S (S.tr y u) input n) := by
    simpa only [observations_apply, trajectory_prepend_succ] using
      congrFun (h.2 (prependInput u input)) (n + 1)
  refine ⟨?_, fun input => ?_⟩
  · simpa only [trajectory_zero] using tail (fun _ => u) 0
  · funext n
    rw [observations_apply, observations_apply]
    exact tail input n

/-- Any relation preserving observations and closed under common updates is contained in
observation equivalence. The relation itself need not be an equivalence. -/
theorem ObservationEquivalent.of_relation {S : Cslib.FLTS X U} {observe : X → O}
    {R : X → X → Prop} (outputs : ∀ ⦃x y⦄, R x y → observe x = observe y)
    (step : ∀ ⦃x y⦄, R x y → ∀ u, R (S.tr x u) (S.tr y u))
    {x y : X} (h : R x y) : ObservationEquivalent S observe x y := by
  refine ⟨outputs h, fun input => ?_⟩
  have run (n : ℕ) : R (trajectory S x input n) (trajectory S y input n) := by
    induction n with
    | zero => simpa only [trajectory_zero] using h
    | succ n ih => simpa only [trajectory_succ] using step ih (input n)
  funext n
  rw [observations_apply, observations_apply]
  exact outputs (run n)

/-- If there is an input value, the time-zero observation can be read from any constant
stream, so equality of all output streams already implies observation equivalence. -/
theorem observationEquivalent_iff_streams [Nonempty U] (S : Cslib.FLTS X U)
    (observe : X → O) (x y : X) :
    ObservationEquivalent S observe x y ↔
      ∀ input : ℕ → U, observations S observe x input = observations S observe y input := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨u⟩ := ‹Nonempty U›
  simpa only [observations_apply, trajectory_zero] using congrFun (h (fun _ => u)) 0

end ControlTheory
