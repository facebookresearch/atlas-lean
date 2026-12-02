/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Congruences.LocalTestability

/-!
# Local testability tests

Compute membership of short Boolean words under the four generators, positive combinations
and relative complement. Also compare two words with the same width-two observations.
-/

namespace Cslib.Language

private def exactlyFalse : Language Bool := {[false]}
private def startsTrue : Language Bool := {[true]} * ⊤
private def endsFalse : Language Bool := ⊤ * {[false]}
private def containsTrueFalse : Language Bool := ⊤ * {[true, false]} * ⊤

private theorem trueFalseFalse_starts : [true, false, false] ∈ startsTrue :=
  _root_.Language.mem_mul.mpr ⟨[true], rfl, [false, false], trivial, rfl⟩

private theorem trueFalseFalse_ends : [true, false, false] ∈ endsFalse :=
  _root_.Language.mem_mul.mpr ⟨[true, false], trivial, [false], rfl, rfl⟩

example : [false, true, false, true] ∈ containsTrueFalse := by
  refine _root_.Language.mem_mul.mpr ⟨[false, true, false], ?_, [true], trivial, rfl⟩
  exact _root_.Language.mem_mul.mpr ⟨[false], trivial, [true, false], rfl, rfl⟩

example : [false, true] ∉ containsTrueFalse := by
  intro h
  rcases _root_.Language.mem_mul.mp h with ⟨p, hp, b, _, he⟩
  rcases _root_.Language.mem_mul.mp hp with ⟨a, _, x, hx, hx'⟩
  obtain rfl := (_root_.Language.mem_singleton _ _).mp hx
  subst p
  have hs := List.infix_append a [true, false] b
  rw [he] at hs
  have hEq := hs.eq_of_length rfl
  contradiction

private def positiveExample : Language Bool := startsTrue ⊓ endsFalse ⊔ exactlyFalse

example : [true, false, false] ∈ positiveExample :=
  Or.inl ⟨trueFalseFalse_starts, trueFalseFalse_ends⟩

example : [false] ∈ positiveExample := Or.inr rfl

example : [true] ∉ positiveExample := by
  intro h
  rcases h with ⟨_, h⟩ | h
  · rcases _root_.Language.mem_mul.mp h with ⟨a, _, x, hx, he⟩
    obtain rfl := (_root_.Language.mem_singleton _ _).mp hx
    have hs := List.suffix_append a [false]
    rw [he] at hs
    have hEq := hs.eq_of_length rfl
    contradiction
  · have hEq := (_root_.Language.mem_singleton _ _).mp h
    contradiction

private theorem positiveExample_testable : IsLocallyTestable false positiveExample :=
  .sup (.inf (.ofPrefix [true] (by decide)) (.ofSuffix [false] (by decide)))
    (.singleton [false] (by decide))

example : IsLocallyTestable false containsTrueFalse := .ofInfix [true, false] (by decide)

private def notExactlyFalse : Language Bool := (⊤ - 1) - exactlyFalse

example : [true] ∈ notExactlyFalse :=
  ⟨⟨trivial, fun h => List.cons_ne_nil _ _ ((_root_.Language.mem_one _).mp h)⟩,
    fun h => Bool.noConfusion (List.cons.inj ((_root_.Language.mem_singleton _ _).mp h)).1⟩
example : [false] ∉ notExactlyFalse := fun h => h.2 rfl
example : [] ∉ notExactlyFalse := fun h => h.1.2 rfl

example : IsLocallyTestable true notExactlyFalse := .compl (.singleton [false] (by decide)) rfl

example : IsLocallyTestable false (⊥ : Language Bool) := .empty
example : IsLocallyTestable false ((⊤ : Language Bool) - 1) := .all

example : ¬ IsLocallyTestable false ({[]} : Language Bool) :=
  fun h => h.not_mem_nil rfl

example : ∃ n : ℕ, 0 < n ∧ ∀ u v : List Bool,
    (∀ x : List Bool, x.length < n → (x <+: u ↔ x <+: v) ∧ (x <:+ u ↔ x <:+ v)) →
    (∀ x : List Bool, x.length = n → (x <:+: u ↔ x <:+: v)) →
    (u ∈ positiveExample ↔ v ∈ positiveExample) :=
  positiveExample_testable.of_positive.exists_window

-- Repeating a third or fourth `true` adds no new width-two factor or shorter boundary.
example (x : List Bool) (hx : x.length < 2) :
    (x <+: List.replicate 3 true ↔ x <+: List.replicate 4 true) ∧
    (x <:+ List.replicate 3 true ↔ x <:+ List.replicate 4 true) := by
  simp only [List.prefix_replicate_iff, List.suffix_replicate_iff,
    show x.length ≤ 3 by omega, show x.length ≤ 4 by omega, true_and, iff_self, and_self]

example (x : List Bool) (hx : x.length = 2) :
    x <:+: List.replicate 3 true ↔ x <:+: List.replicate 4 true := by
  simp only [List.infix_replicate_iff, hx, show 2 ≤ 3 by decide, show 2 ≤ 4 by decide, true_and]

end Cslib.Language
