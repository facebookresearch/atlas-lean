/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.FormalInconsistency

namespace FormalInconsistencyTests

open MathlibExt.Logic.FormalInconsistency

-- Consequence here is just assumption membership and negation fixes each formula. The
-- singleton theory at `true` is contradictory but does not entail `false`.
private def membership (Γ : Set Bool) (b : Bool) : Prop := b ∈ Γ

example : Paraconsistent membership id := by
  refine ⟨{true}, ⟨true, by simp [membership], by simp [membership]⟩, ?_⟩
  intro h
  simpa [membership] using h false

-- The consistency premise `univ` forces explosion but is already trivial by itself;
-- in particular it fails the nontriviality requirement of gentle explosion.
example (Γ : Set Bool) : ¬ GentlyExplosiveTheory membership id (fun _ => Set.univ) Γ := by
  rintro ⟨⟨a, hp, _⟩, _⟩
  apply hp
  intro b
  simp [membership]

-- In a logic with an always-valid explosion principle no choice of consistency premises
-- makes it an LFI, even when some theories are not already trivial.
example (Δ : Bool → Set Bool) : ¬ IsLFI (fun Γ b => b ∈ Γ ∨ Γ = Set.univ) not Δ := by
  intro h
  apply h.1
  intro Γ a b
  left
  cases a <;> cases b <;> simp

end FormalInconsistencyTests
