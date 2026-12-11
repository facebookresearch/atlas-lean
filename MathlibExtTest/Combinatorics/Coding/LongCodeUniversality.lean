/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.LongCodeUniversality
import Mathlib.Tactic

namespace LongCodeUniversalityTest

open MathlibExt.Combinatorics.Coding.LongCodeUniversality

private abbrev Msg := Bool × Bool
private def E (x : Msg) : Fin 3 → Bool := ![x.1, x.2, x.1 && x.2]
private def D (x : Msg) : Fin 3 → Bool := ![x.1 && x.2, x.1, x.2]
private def X (x : Msg) : Fin 3 → Bool := ![x.1, x.2, xor x.1 x.2]

private lemma distinctE : ∀ i j, i ≠ j → ∃ x, E x i ≠ E x j := by decide
private lemma distinctD : ∀ i j, i ≠ j → ∃ x, D x i ≠ D x j := by decide
private lemma distinctX : ∀ i j, i ≠ j → ∃ x, X x i ≠ X x j := by decide

-- Coordinate order is irrelevant, but the AND truth table and XOR truth table cannot be
-- interchanged by a position permutation. These statements fix the message labels.
example : ∃ e : Fin 3 ≃ Fin 3, ∀ x i, E x i = D x (e i) := by
  apply (reindex_iff E D distinctE distinctD).2
  ext g
  change (∃ i, (fun x ↦ E x i) = g) ↔ ∃ j, (fun x ↦ D x j) = g
  revert g; decide +kernel

example : ¬∃ e : Fin 3 ≃ Fin 3, ∀ x i, E x i = X x (e i) := by
  intro h
  have hr := (reindex_iff E X distinctE distinctX).1 h
  have hm : (fun x : Msg ↦ x.1 && x.2) ∈ Set.range (fun i x ↦ E x i) := ⟨2, rfl⟩
  rw [hr] at hm
  exact (by decide : ¬∃ i, (fun x ↦ X x i) = (fun x : Msg ↦ x.1 && x.2)) hm

-- With four labels the long table has sixteen different coordinate functions, including
-- nonlinear ones. Repeating a coordinate permits seventeen positions, but violates the premise.
example : Fintype.card (Msg → Bool) = 16 := by decide
example : ¬Nonempty (Fin 17 ↪ (Msg → Bool)) := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.injective
  exact (by decide : ¬ Fintype.card (Fin 17) ≤ Fintype.card (Msg → Bool)) h

end LongCodeUniversalityTest
