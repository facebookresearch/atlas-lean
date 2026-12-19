/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.WSkS.RunFormula
import Batteries.Tactic.Lint

/-! # Boundary tests for WSkS run formulas -/

namespace Cslib.Logic.WSkS

universe v

open FirstOrder Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

-- No accepting assignment is possible with an empty state type, even on a nullary term.
example {L : Language.{0, v}} [Finite (Symbol L)] {k m : ℕ} (B : BottomUpTreeAutomaton L (Fin 0))
    (bd : ∀ {r}, L.Functions r → r ≤ k) (e : Fin m ≃ Symbol L) (f : L.Functions 0) :
    (.func f Fin.elim0 : L.Term Empty) ∉
      (runFormula B bd e (Equiv.refl _)).rankedTreeLanguage bd e := by
  intro h
  have eqL := runFormula_rankedTreeLanguage (L := L) (Q := Fin 0) B bd e (Equiv.refl (Fin 0))
  have ha : (.func f Fin.elim0 : L.Term Empty) ∈ B.language := (Set.ext_iff.mp eqL _).mp h
  obtain ⟨q, _, _⟩ := (B.mem_language_iff _).mp ha
  exact q.elim0

-- A nullary term needs an allowed nullary transition into a final state. No determinism or
-- totality hypothesis is available.
example {L : Language.{0, v}} {Q : Type*} [Finite (Symbol L)] [Finite Q] {k m d : ℕ}
    (B : BottomUpTreeAutomaton L Q) (bd : ∀ {r}, L.Functions r → r ≤ k)
    (e : Fin m ≃ Symbol L) (s : Fin d ≃ Q) (f : L.Functions 0) :
    (.func f Fin.elim0 : L.Term Empty) ∈ (runFormula B bd e s).rankedTreeLanguage bd e ↔
      ∃ q ∈ B.final, B.step f Fin.elim0 q := by
  have eqL := runFormula_rankedTreeLanguage (L := L) (Q := Q) B bd e s
  apply (Set.ext_iff.mp eqL (.func f Fin.elim0)).trans
  rw [BottomUpTreeAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q, hf, hr⟩
    obtain ⟨qs, h, _⟩ := (BottomUpTreeAutomaton.exists_run_func_iff ..).mp hr
    exact ⟨q, hf, Subsingleton.elim qs Fin.elim0 ▸ h⟩
  · rintro ⟨q, hf, h⟩
    exact ⟨q, hf, (BottomUpTreeAutomaton.exists_run_func_iff ..).mpr
      ⟨Fin.elim0, h, fun i => i.elim0⟩⟩

end Cslib.Logic.WSkS

#lint only unusedArguments in CSLibExt.Logics.WSkS.RunFormula

#print axioms Cslib.Logic.WSkS.runFormula_rankedTreeLanguage
