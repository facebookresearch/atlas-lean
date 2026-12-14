/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Semantics.LTS.Simulation

/-!
# Matching infinite labelled executions

A simulation can match an entire infinite execution from any related initial state. Every
label is kept, and the two state streams are related at every position. For a simulation map
whose graph also simulates in the reverse direction, the image of the infinite executions
from a fixed state is exactly the infinite executions from its image.
-/

@[expose] public section

namespace Cslib.LTS

variable {X Y Label Obs : Type*} {S : LTS X Label} {T : LTS Y Label}

/-- Match an infinite run from a specified related start, preserving labels and the state relation
at every time. Each chosen successor serves as the start of the next matching step. -/
theorem IsSimulation.match_omegaExecution {r : X → Y → Prop} (sim : IsSimulation S T r)
    {xs : ωSequence X} {labels : ωSequence Label} (run : S.OmegaExecution xs labels)
    {y : Y} (start : r (xs 0) y) :
    ∃ ys : ωSequence Y, ys 0 = y ∧ T.OmegaExecution ys labels ∧ ∀ n, r (xs n) (ys n) := by
  have next (n : ℕ) (b : {z : Y // r (xs n) z}) :
      ∃ z : Y, T.Tr b.val (labels n) z ∧ r (xs (n + 1)) z :=
    sim b.property (labels n) (xs (n + 1)) (run n)
  let step (n : ℕ) (b : {z : Y // r (xs n) z}) : {z : Y // r (xs (n + 1)) z} :=
    ⟨Classical.choose (next n b), (Classical.choose_spec (next n b)).2⟩
  let witness (n : ℕ) : {z : Y // r (xs n) z} :=
    Nat.rec (motive := fun k => {z : Y // r (xs k) z}) ⟨y, start⟩ step n
  refine ⟨⟨fun n => (witness n).val⟩, rfl, ?_, fun n => (witness n).property⟩
  intro n
  exact (Classical.choose_spec (next n (witness n))).1

/-- A simulation map preserves every transition in the pointwise image of an infinite run. -/
theorem IsSimulationMap.map_omegaExecution {f : X → Y} (forward : IsSimulationMap S T f)
    {xs : ωSequence X} {labels : ωSequence Label} (run : S.OmegaExecution xs labels) :
    T.OmegaExecution ⟨fun n => f (xs n)⟩ labels :=
  fun n => forward (xs n) (labels n) (xs (n + 1)) (run n)

/-- If the reverse graph of a simulation map is a simulation, any run from `f x` lifts from
`x` without changing its labels. The pointwise image must be the whole prescribed run. -/
theorem omegaExecution_iff_exists_anchored_lift {f : X → Y} (forward : IsSimulationMap S T f)
    (back : IsSimulation T S (fun y x => f x = y)) (x : X) (ys : ωSequence Y)
    (labels : ωSequence Label) (start : f x = ys 0) :
    T.OmegaExecution ys labels ↔ ∃ xs : ωSequence X,
      xs 0 = x ∧ S.OmegaExecution xs labels ∧ ∀ n, f (xs n) = ys n := by
  constructor
  · exact fun run => back.match_omegaExecution run start
  · rintro ⟨xs, _, run, image⟩ n
    simpa only [image n, image (n + 1)] using
      forward (xs n) (labels n) (xs (n + 1)) (run n)

/-- When related states have equal observations, a simulation also matches a prescribed
observation stream, not just the label stream. -/
theorem IsSimulation.match_omegaExecution_observations {r : X → Y → Prop}
    (sim : IsSimulation S T r) (observeS : X → Obs) (observeT : Y → Obs)
    (compatible : ∀ ⦃a b⦄, r a b → observeS a = observeT b)
    {xs : ωSequence X} {labels : ωSequence Label} (run : S.OmegaExecution xs labels)
    {y : Y} (start : r (xs 0) y) :
    ∃ ys : ωSequence Y, ys 0 = y ∧ T.OmegaExecution ys labels ∧
      ∀ n, observeS (xs n) = observeT (ys n) := by
  obtain ⟨ys, hstart, hrun, hrel⟩ := sim.match_omegaExecution run start
  exact ⟨ys, hstart, hrun, fun n => compatible (hrel n)⟩

end Cslib.LTS
