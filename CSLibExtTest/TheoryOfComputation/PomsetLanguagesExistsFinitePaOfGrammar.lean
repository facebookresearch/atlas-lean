/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsFinitePaOfGrammar

/-!
# Tests for finite pomset automata from grammars
-/

namespace Cslib.Pomset

private noncomputable def recursiveGrammar : Grammar Bool Bool := by
  classical
  exact
    { start := false
      rules := {(false, .var true), (true, .empty), (true, .letter false),
        (true, .seq (.letter false) (.par (.letter true) (.var true)))} }

private def extendPomset (p : Pom Bool) : Pom Bool :=
  seq (atom false) (par (atom true) p)

example : ∃ (n : ℕ) (A : PA (Fin n) Bool) (q : Fin n),
    empty ∈ A.language q ∧ atom false ∈ A.language q ∧
      extendPomset (extendPomset (atom false)) ∈ A.language q := by
  obtain ⟨n, A, q, hA⟩ := exists_finite_pa_of_grammar recursiveGrammar
  have accept {p} (h : recursiveGrammar.Derives (.var true) p) : p ∈ A.language q := by
    rw [hA]
    exact .rule (by simp [recursiveGrammar]) h
  have extend {p} (h : recursiveGrammar.Derives (.var true) p) :
      recursiveGrammar.Derives (.var true) (extendPomset p) :=
    .rule (by simp [recursiveGrammar]) (.seq (.letter false) (.par (.letter true) h))
  have hEmpty : recursiveGrammar.Derives (.var true) empty :=
    .rule (by simp [recursiveGrammar]) .empty
  have hLetter : recursiveGrammar.Derives (.var true) (atom false) :=
    .rule (by simp [recursiveGrammar]) (.letter false)
  exact ⟨n, A, q, accept hEmpty, accept hLetter, accept (extend (extend hLetter))⟩

private noncomputable def unproductiveGrammar : Grammar Bool Bool := by
  classical
  exact { start := false, rules := {(false, .var false), (true, .letter true)} }

private theorem unproductive_start {t : Term Bool Bool} {p : Pom Bool}
    (h : unproductiveGrammar.Derives t p) : t ≠ .var false := by
  induction h with
  | empty => simp
  | letter => simp
  | seq => simp
  | par => simp
  | @rule n t p hr _ ih =>
      intro he
      have hn : n = false := Term.var.inj he
      subst n
      exact ih (by simpa [unproductiveGrammar] using hr)

example : ∃ (n : ℕ) (A : PA (Fin n) Bool) (q : Fin n), A.language q = ∅ := by
  obtain ⟨n, A, q, hA⟩ := exists_finite_pa_of_grammar unproductiveGrammar
  refine ⟨n, A, q, ?_⟩
  rw [hA]
  ext p
  constructor
  · intro hp
    exact (unproductive_start hp rfl).elim
  · intro hp
    exact hp.elim

end Cslib.Pomset
