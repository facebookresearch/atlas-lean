/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.GuessingRepeatedLetter

namespace Cslib.Automata.Register.GuessingRepeatedLetterTests

open Cslib.Automata.Register

/-! ### The automaton accepts exactly the words whose last letter is fresh -/

-- The empty word and the one-letter words are accepted.
example : ([] : List (Unit × ℕ)) ∈ (lastFreshGNRA (eqStructure ℕ) Unit).language := by
  rw [lastFreshGNRA_language]
  exact nil_notMem_lastRepeated

example : [((), 4)] ∈ (lastFreshGNRA (eqStructure ℕ) Unit).language := by
  rw [lastFreshGNRA_language, cons_mem_compl_lastRepeated_iff]
  exact Or.inl rfl

-- `0 0 1`: the last letter `1` is fresh, so the word is accepted.
example : [((), 0), ((), 0), ((), 1)] ∈ (lastFreshGNRA (eqStructure ℕ) Unit).language := by
  rw [lastFreshGNRA_language, cons_mem_compl_lastRepeated_iff]
  exact Or.inr ⟨[((), 0)], ((), 1), rfl, by decide, by simp⟩

-- `0 1 2` is accepted; `0 1 1`, `0 1 0` and `0 0` are rejected.
example : [((), 0), ((), 1), ((), 2)] ∈ (lastFreshGNRA (eqStructure ℕ) Unit).language := by
  rw [lastFreshGNRA_language, cons_mem_compl_lastRepeated_iff]
  exact Or.inr ⟨[((), 1)], ((), 2), rfl, by decide, by simp⟩

example : [((), 0), ((), 1), ((), 1)] ∉ (lastFreshGNRA (eqStructure ℕ) Unit).language := by
  rw [lastFreshGNRA_language]
  intro h
  exact h (show [((), 0), ((), 1)] ++ [((), (1 : ℕ))] ∈ (lastRepeated : Language (Unit × ℕ)) from
    append_singleton_mem_lastRepeated.mpr (by simp))

example : [((), 0), ((), 1), ((), 0)] ∉ (lastFreshGNRA (eqStructure ℕ) Unit).language := by
  rw [lastFreshGNRA_language]
  intro h
  exact h (show [((), 0), ((), 1)] ++ [((), (0 : ℕ))] ∈ (lastRepeated : Language (Unit × ℕ)) from
    append_singleton_mem_lastRepeated.mpr (by simp))

example : [((), 0), ((), 0)] ∉ (lastFreshGNRA (eqStructure ℕ) Unit).language := by
  rw [lastFreshGNRA_language]
  intro h
  exact h (show [((), 0)] ++ [((), (0 : ℕ))] ∈ (lastRepeated : Language (Unit × ℕ)) from
    append_singleton_mem_lastRepeated.mpr (by simp))

/-! ### An explicit accepting run that guesses -/

-- On `0 0 1`: read `0` and guess `1`, read `0` (not `1`), read `1` and stop.
example : (lastFreshGNRA (eqStructure ℕ) Unit).Run (Config.init .start)
    [((), 0), ((), 0), ((), 1)] ⟨.fin, fun _ => some 1⟩ :=
  .cons (lastFreshGNRA_step_start_guess _ ((), 0) (by decide))
    (.cons (lastFreshGNRA_step_wait_ne ((), 0) (by decide))
      (.cons (lastFreshGNRA_step_wait_eq ((), 1) rfl) (.nil _)))

example : LastFreshState.fin ∈ (lastFreshGNRA (eqStructure ℕ) Unit).accept := by
  simp [lastFreshGNRA]

-- Nothing can be read after the stop state.
example (w : List (Unit × ℕ)) (c : Config LastFreshState ℕ 1)
    (h : (lastFreshGNRA (eqStructure ℕ) Unit).Run ⟨.fin, fun _ => some 1⟩ (((), 5) :: w) c) :
    False := by
  have := (lastFreshGNRA_run_fin h).1
  cases this

/-! ### Theorem 1 fails with guessing -/

example : IsOneGuessingNRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ))ᶜ :=
  isOneGuessingNRARecognizable_compl_lastRepeated

example : ¬IsNRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ))ᶜ :=
  (isGuessingNRARecognizable_compl_lastRepeated_and_not_isNRARecognizable).2

example : ¬IsDRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ))ᶜ :=
  (not_isDRARecognizable_of_guessing_and_coGuessing).2.2.2

example : ¬∀ L : Language (Unit × ℕ), IsGuessingNRARecognizable (eqStructure ℕ) L →
    IsGuessingNRARecognizable (eqStructure ℕ) Lᶜ → IsDRARecognizable (eqStructure ℕ) L :=
  not_forall_guessing_and_coGuessing_imp_dra

example : IsGuessingNRARecognizable (eqStructure ℕ)
    (lastRepeated : Language (Unit × ℕ))ᶜ.reverse :=
  isGuessingNRARecognizable_reverse_compl_lastRepeated

end Cslib.Automata.Register.GuessingRepeatedLetterTests
