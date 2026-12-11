/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.RepeatedLetterOrder

namespace Cslib.Automata.Register.RepeatedLetterTests

open Cslib.Automata.Register

/-! ### Example 1 versus Example 2: the languages differ -/

-- The empty word lies in neither language, and in the complement of Example 2.
example : ([] : List (Unit × ℕ)) ∉ (firstRepeated : Language (Unit × ℕ)) :=
  nil_notMem_firstRepeated

example : ([] : List (Unit × ℕ)) ∉ (lastRepeated : Language (Unit × ℕ)) :=
  nil_notMem_lastRepeated

example : ([] : List (Unit × ℕ)) ∈ (lastRepeated : Language (Unit × ℕ))ᶜ :=
  nil_notMem_lastRepeated

-- One-letter words lie in neither language.
example : [((), 4)] ∉ (firstRepeated : Language (Unit × ℕ)) := by simp

example : [((), 4)] ∉ (lastRepeated : Language (Unit × ℕ)) := by
  rw [show [((), 4)] = ([] : List (Unit × ℕ)) ++ [((), 4)] from rfl,
    append_singleton_mem_lastRepeated]
  simp

-- `0 0 1`: the first letter repeats, the last letter does not.
example : [((), 0), ((), 0), ((), 1)] ∈ (firstRepeated : Language (Unit × ℕ)) := by simp

example : [((), 0), ((), 0), ((), 1)] ∉ (lastRepeated : Language (Unit × ℕ)) := by
  rw [show [((), 0), ((), 0), ((), 1)] = [((), 0), ((), 0)] ++ [((), 1)] from rfl,
    append_singleton_mem_lastRepeated]
  simp

-- `0 1 1`: the last letter repeats, the first letter does not.
example : [((), 0), ((), 1), ((), 1)] ∉ (firstRepeated : Language (Unit × ℕ)) := by simp

example : [((), 0), ((), 1), ((), 1)] ∈ (lastRepeated : Language (Unit × ℕ)) := by
  rw [show [((), 0), ((), 1), ((), 1)] = [((), 0), ((), 1)] ++ [((), 1)] from rfl,
    append_singleton_mem_lastRepeated]
  simp

example : (firstRepeated : Language (Unit × ℕ)) ≠ lastRepeated :=
  firstRepeated_ne_lastRepeated () (show (0 : ℕ) ≠ 1 by decide)

-- Example 2 is the reversal of Example 1.
example : (lastRepeated : Language (Unit × ℕ)) = (firstRepeated : Language (Unit × ℕ)).reverse :=
  lastRepeated_eq_reverse_firstRepeated

/-! ### The automata accept exactly the expected words -/

example : [((), 0), ((), 0), ((), 1)] ∈ (firstRepeatedDRA (eqStructure ℕ) Unit).language := by
  rw [firstRepeatedDRA_language]
  simp

example : [((), 0), ((), 1), ((), 1)] ∉ (firstRepeatedDRA (eqStructure ℕ) Unit).language := by
  rw [firstRepeatedDRA_language]
  simp

example : [((), 0), ((), 1), ((), 1)] ∈ (lastRepeatedNRA (eqStructure ℕ) Unit).language := by
  rw [lastRepeatedNRA_language,
    show [((), 0), ((), 1), ((), 1)] = [((), 0), ((), 1)] ++ [((), 1)] from rfl,
    append_singleton_mem_lastRepeated]
  simp

example : [((), 0), ((), 0), ((), 1)] ∉ (lastRepeatedNRA (eqStructure ℕ) Unit).language := by
  rw [lastRepeatedNRA_language,
    show [((), 0), ((), 0), ((), 1)] = [((), 0), ((), 0)] ++ [((), 1)] from rfl,
    append_singleton_mem_lastRepeated]
  simp

example : ([] : List (Unit × ℕ)) ∉ (lastRepeatedNRA (eqStructure ℕ) Unit).language := by
  rw [lastRepeatedNRA_language]
  exact nil_notMem_lastRepeated

-- An explicit accepting run of the Example 2 automaton on `0 1 1`, independent of the language
-- theorem: loop at `idle`, store `1`, then match the last `1`.
example : [((), 0), ((), 1), ((), 1)] ∈ (lastRepeatedNRA (eqStructure ℕ) Unit).language := by
  let A := lastRepeatedNRA (eqStructure ℕ) Unit
  have h1 : A.Step (Config.init .idle) ((), 0) (Config.init .idle) :=
    ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨(), Or.inl rfl⟩, rfl, rfl, rfl,
      QFFormula.evalPartial_top _ _, rfl⟩
  have h2 : A.Step (Config.init .idle) ((), 1) ⟨.wait, fun _ => some 1⟩ :=
    ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨(), Or.inr (Or.inl rfl)⟩, rfl, rfl, rfl,
      QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
  have h3 : A.Step ⟨.wait, fun _ => some 1⟩ ((), 1) ⟨.done, fun _ => some 1⟩ :=
    ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨(), Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, rfl, rfl, rfl,
      evalPartial_regEqGuard.mpr rfl, rfl⟩
  exact (A.mem_language_iff _).mpr ⟨.idle, rfl, _, .cons h1 (.cons h2 (.cons h3 (.nil _))), rfl⟩

-- The Example 1 automaton is deterministic; the Example 2 automaton is not.
example : (firstRepeatedDRA (eqStructure ℕ) Unit).IsDeterministic :=
  firstRepeatedDRA_isDeterministic

example : ¬(lastRepeatedNRA (eqStructure ℕ) Unit).IsDeterministic := by
  intro hdet
  have h := hdet.2 ⟨.idle, (), .top, none, .idle⟩
    (mem_lastRepeatedNRA_rules.mpr ⟨(), Or.inl rfl⟩) ⟨.idle, (), .top, some 0, .wait⟩
    (mem_lastRepeatedNRA_rules.mpr ⟨(), Or.inr (Or.inl rfl)⟩) rfl rfl
    ⟨fun _ => (0 : ℕ), 0, trivial, trivial⟩
  cases h.1

/-! ### Examples 2 and 3 over equality atoms -/

example : IsOneNRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ)) :=
  isOneNRARecognizable_lastRepeated

example : ¬IsDRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ)) :=
  not_isDRARecognizable_lastRepeated

example : ¬IsNRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ))ᶜ :=
  not_isNRARecognizable_compl_lastRepeated

-- The criterion also covers labelled alphabets with more than one label.
example : ¬IsDRARecognizable (eqStructure ℕ) (lastRepeated : Language (Bool × ℕ)) :=
  not_isDRARecognizable_lastRepeated

-- The reversal of Example 3 is deterministically recognizable.
example : IsDRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ))ᶜ.reverse :=
  isDRARecognizable_reverse_compl_lastRepeated

-- Example 3 contains the empty word, every one-letter word, and `0 0 1`, but not `0 1 1`.
example : [((), 4)] ∈ (lastRepeated : Language (Unit × ℕ))ᶜ :=
  mem_compl_lastRepeated_iff.mpr (Or.inr ⟨[], ((), 4), rfl, by simp⟩)

example : [((), 0), ((), 0), ((), 1)] ∈ (lastRepeated : Language (Unit × ℕ))ᶜ :=
  mem_compl_lastRepeated_iff.mpr (Or.inr ⟨[((), 0), ((), 0)], ((), 1), rfl, by simp⟩)

example : [((), 0), ((), 1), ((), 1)] ∉ (lastRepeated : Language (Unit × ℕ))ᶜ := by
  intro h
  rcases mem_compl_lastRepeated_iff.mp h with h | ⟨t, q, h, hq⟩
  · cases h
  · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp
      (h.symm.trans (show [((), 0), ((), 1), ((), 1)] = [((), 0), ((), 1)] ++ [((), (1 : ℕ))]
        from rfl))
    simp at hq

/-! ### Example 4: ordered atoms -/

example : ([] : List (Unit × ℚ)) ∈ (lastFreshOrderNRA (Atom := ℚ) Unit).language := by
  rw [lastFreshOrderNRA_language]
  exact nil_notMem_lastRepeated

-- `3 1 2`: the last letter is fresh, so the two-register automaton accepts.
example : [((), (3 : ℚ)), ((), 1), ((), 2)] ∈ (lastFreshOrderNRA (Atom := ℚ) Unit).language := by
  rw [lastFreshOrderNRA_language]
  refine mem_compl_lastRepeated_iff.mpr (Or.inr ⟨[((), 3), ((), 1)], ((), 2), rfl, ?_⟩)
  norm_num

-- `1 2 1`: the last letter repeats, so it rejects.
example : [((), (1 : ℚ)), ((), 2), ((), 1)] ∉ (lastFreshOrderNRA (Atom := ℚ) Unit).language := by
  have hm : [((), (1 : ℚ)), ((), 2), ((), 1)] ∈ (lastRepeated : Language (Unit × ℚ)) := by
    rw [show [((), (1 : ℚ)), ((), 2), ((), 1)] = [((), 1), ((), 2)] ++ [((), (1 : ℚ))] from rfl,
      append_singleton_mem_lastRepeated]
    simp
  rw [lastFreshOrderNRA_language]
  exact fun h => h hm

example : IsNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ))ᶜ :=
  isNRARecognizable_compl_lastRepeated_order

-- The construction needs only a linear order, e.g. the integers.
example : IsNRARecognizable (orderStructure ℤ) (lastRepeated : Language (Unit × ℤ))ᶜ :=
  isNRARecognizable_compl_lastRepeated_order

-- Theorem 1 fails over `(ℚ, ≤)`.
example :
    IsNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ)) ∧
      IsNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ))ᶜ ∧
      ¬IsDRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ)) ∧
      ¬IsDRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ))ᶜ :=
  theorem1_fails_rat

-- The bump automorphism used for `ℚ` moves `c` and fixes the points at distance `1 / 2`.
example : ratBump 2 2 = 9 / 4 := by norm_num [ratBump_self]

example : ratBump 2 3 = 3 := ratBump_of_far (Or.inr (by norm_num))

example : ratBump 2 1 = 1 := ratBump_of_far (Or.inl (by norm_num))

end Cslib.Automata.Register.RepeatedLetterTests
