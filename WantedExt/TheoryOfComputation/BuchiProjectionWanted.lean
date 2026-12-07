/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.NA.BuchiEmptiness
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Cslib.BuchiProjectionWanted

open Cslib.Automata.NA Cslib.Automata.ωAcceptor

/-- Delete the last Boolean component of a letter, retaining its base symbol. -/
public def projectLetter {A : Type*} (n : ℕ) (c : A × (Fin (n + 1) → Bool)) :
    A × (Fin n → Bool) :=
  (c.1, Fin.init c.2)

/-- Büchi-recognizable languages are closed under deletion of the last Boolean component,
extended letterwise by `ωLanguage.map`. The recognizing automaton has the same states,
initial states, and accepting states; on a projected letter it guesses an original letter
and follows its transition. Acceptance is the Büchi condition of
`Cslib.Automata.NA.Buchi.mem_language_iff`.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel,
May 1996, proof of Theorem 3.1, carried over to infinite words in the proof of Theorem 5.9. -/
public theorem_wanted buchi_projection_wanted {State A : Type*} (n : ℕ)
    (na : Buchi State (A × (Fin (n + 1) → Bool)))
    (L : ωLanguage (A × (Fin (n + 1) → Bool))) (hL : language na = L) :
    ∃ nb : Buchi State (A × (Fin n → Bool)),
      nb.start = na.start ∧
      nb.accept = na.accept ∧
      (∀ (s : State) (b : A × (Fin n → Bool)) (t : State),
        nb.Tr s b t ↔ ∃ c : A × (Fin (n + 1) → Bool),
          projectLetter n c = b ∧ na.Tr s c t) ∧
      language nb = L.map (projectLetter n)

end Cslib.BuchiProjectionWanted
