/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Feedback with controller memory

A controller reads the current observation. It chooses the plant input and updates its
memory from the same pre-update observation. Pairing the plant and memory states gives
an autonomous system. A map of memories that respects both actions and memory updates
preserves the plant trajectory and the sequence of plant inputs.
-/

@[expose] public section

namespace ControlTheory

/-- A deterministic controller with memory `M`, observations `Y`, and plant inputs `U`. -/
structure StatefulController (M Y U : Type*) where
  /-- Select the current plant input using the old memory and current observation. -/
  action : M → Y → U
  /-- Compute the new memory from the same old memory and observation. -/
  advance : M → Y → M

variable {X M N Y U : Type*}

/-- Close a plant with a stateful controller. Both updates use the observation of the old state. -/
def closedFeedback (S : Cslib.FLTS X U) (observe : X → Y) (C : StatefulController M Y U) :
    Cslib.FLTS (X × M) Unit :=
  ⟨fun p _ => (S.tr p.1 (C.action p.2 (observe p.1)), C.advance p.2 (observe p.1))⟩

/-- The closed-loop plant and memory states, starting from the supplied pair. -/
def feedbackStates (S : Cslib.FLTS X U) (observe : X → Y) (C : StatefulController M Y U)
    (x₀ : X) (m₀ : M) : ℕ → X × M :=
  trajectory (closedFeedback S observe C) (x₀, m₀) (fun _ => ())

/-- The input stream selected by the controller along its closed-loop run. -/
def feedbackInputs (S : Cslib.FLTS X U) (observe : X → Y) (C : StatefulController M Y U)
    (x₀ : X) (m₀ : M) (n : ℕ) : U :=
  let p := feedbackStates S observe C x₀ m₀ n
  C.action p.2 (observe p.1)

/-- The closed-loop trajectory starts at the given plant and memory state. -/
theorem feedbackStates_zero (S : Cslib.FLTS X U) (observe : X → Y)
    (C : StatefulController M Y U) (x₀ : X) (m₀ : M) :
    feedbackStates S observe C x₀ m₀ 0 = (x₀, m₀) := by
  simp only [feedbackStates, trajectory_zero]

/-- One step updates the plant and the memory using the same pre-update observation. -/
theorem feedbackStates_succ (S : Cslib.FLTS X U) (observe : X → Y)
    (C : StatefulController M Y U) (x₀ : X) (m₀ : M) (n : ℕ) :
    feedbackStates S observe C x₀ m₀ (n + 1) =
      let p := feedbackStates S observe C x₀ m₀ n
      (S.tr p.1 (C.action p.2 (observe p.1)), C.advance p.2 (observe p.1)) := by
  simp only [feedbackStates, trajectory_succ, closedFeedback]

/-- The plant projection is the open-loop trajectory on the stream chosen by the controller. -/
theorem feedbackPlant_eq_trajectory (S : Cslib.FLTS X U) (observe : X → Y)
    (C : StatefulController M Y U) (x₀ : X) (m₀ : M) :
    (fun n => (feedbackStates S observe C x₀ m₀ n).1) =
      trajectory S x₀ (feedbackInputs S observe C x₀ m₀) := by
  apply eq_trajectory_of_recurrence
  · rw [feedbackStates_zero]
  · intro n
    simp only [feedbackStates_succ, feedbackInputs]

/-- Mapping controller memories carries the paired trajectory to the other controller's
trajectory when actions and memory updates agree under the map. -/
theorem feedbackStates_map_memory (S : Cslib.FLTS X U) (observe : X → Y)
    (C : StatefulController M Y U) (D : StatefulController N Y U) (q : M → N)
    (act : ∀ m y, D.action (q m) y = C.action m y)
    (step : ∀ m y, q (C.advance m y) = D.advance (q m) y)
    (x₀ : X) (m₀ : M) (n : ℕ) :
    ((feedbackStates S observe C x₀ m₀ n).1, q (feedbackStates S observe C x₀ m₀ n).2) =
      feedbackStates S observe D x₀ (q m₀) n := by
  induction n with
  | zero => simp only [feedbackStates_zero]
  | succ n ih =>
    rw [feedbackStates_succ S observe C x₀ m₀ n, feedbackStates_succ S observe D x₀ (q m₀) n, ← ih]
    simp only [act, step]

/-- A memory map respecting actions and updates also preserves the chosen input stream. -/
theorem feedbackInputs_eq_of_memoryMap (S : Cslib.FLTS X U) (observe : X → Y)
    (C : StatefulController M Y U) (D : StatefulController N Y U) (q : M → N)
    (act : ∀ m y, D.action (q m) y = C.action m y)
    (step : ∀ m y, q (C.advance m y) = D.advance (q m) y)
    (x₀ : X) (m₀ : M) :
    feedbackInputs S observe C x₀ m₀ = feedbackInputs S observe D x₀ (q m₀) := by
  funext n
  simp only [feedbackInputs]
  rw [← feedbackStates_map_memory S observe C D q act step x₀ m₀ n, act]

end ControlTheory
