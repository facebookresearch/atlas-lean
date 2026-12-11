/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.NA.FlipFinals

/-! # Two independent failure modes for exchanging final states -/

namespace FlipFinalTests

private def fork : NFA Unit Bool := ⟨fun _ _ => Set.univ, {false}, {false}⟩

-- The length-one input has both a final and a nonfinal endpoint.
example : (fork.withFinals ({false} : Set Bool)ᶜ).accepts ≠
    (fork.withFinals {false}).acceptsᶜ := by
  intro e
  have co := ((NFA.flip_finals_iff _ _).mp e [()]).2
  have reach : fork.eval [()] = Set.univ := by simp [fork]
  rw [reach] at co
  rcases co with h | h
  · have bad := h (Set.mem_univ true); exact Bool.noConfusion bad
  · exact Set.disjoint_left.mp h (Set.mem_univ false) rfl

private def stuck : NFA Unit Unit := ⟨fun _ _ => ∅, {()}, ∅⟩

-- There is no disagreement among endpoints, but there is no run at all on one letter.
example : (stuck.withFinals (∅ : Set Unit)ᶜ).accepts ≠ (stuck.withFinals ∅).acceptsᶜ := by
  intro e
  have h := ((NFA.flip_finals_iff _ _).mp e [()]).1
  simp [stuck] at h

private def debris : NFA Unit Bool where
  step q _ := if q then Set.univ else {false}
  start := {false}
  accept := ∅

-- Even a branching transition is harmless if no word reaches its source.
example (F : Set Bool) : (debris.withFinals Fᶜ).accepts = (debris.withFinals F).acceptsᶜ := by
  apply (NFA.flip_all_finals_iff _).mpr _ F
  intro w
  refine ⟨false, ?_⟩
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [NFA.eval_append_singleton, ih, NFA.stepSet_singleton]
    rfl

end FlipFinalTests
