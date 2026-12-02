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

-- Membership consequence on a three-cycle has a genuine singleton consistency connective:
-- either sign together with consistency misses a formula, but all three exhaust `Fin 3`.
private def cyclicLFI : Set (Fin 3) → Fin 3 → Prop := fun Γ b => b ∈ Γ

private theorem cyclic_isLFI :
    IsLFI cyclicLFI (· + 1) (fun a => {a + 2}) := by
  constructor
  · intro h
    have bad := h ∅ (0 : Fin 3) (2 : Fin 3)
    simp [cyclicLFI, Set.mem_insert_iff] at bad
  · intro Γ
    constructor
    · refine ⟨0, ?_, ?_⟩
      · intro h
        have bad := h 1
        change (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 0 + 2 at bad
        exact (by decide : ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 0 + 2)) bad
      · intro h
        have bad := h 0
        change (0 : Fin 3) = 0 + 1 ∨ (0 : Fin 3) = 0 + 2 at bad
        exact (by decide : ¬ ((0 : Fin 3) = 0 + 1 ∨ (0 : Fin 3) = 0 + 2)) bad
    · intro a b
      have counts : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
      rcases counts a b with h | h | h <;> subst b <;> simp [cyclicLFI]

-- A native two-formula base does not become paraconsistent when its positive fragment is
-- identified with part of a three-formula logic. There is no need to extend its consequence
-- relation to the foreign third formula.
example (left : Unit ↪ Fin 3) (right : Unit ↪ Bool) :
    IsCSystemWithConsistencyOver cyclicLFI (· + 1) membership not {(· + 2)} left right := by
  refine ⟨⟨_, Set.mem_singleton _, cyclic_isLFI⟩, ?_, ?_⟩
  · rintro ⟨Γ, ⟨a, ha, hna⟩, hn⟩
    apply hn
    intro b
    cases a <;> cases b <;> first | exact ha | exact hna
  · intro Γ a
    simp [cyclicLFI, membership]

end FormalInconsistencyTests
