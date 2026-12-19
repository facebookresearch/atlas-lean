/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.FunctionalityCutoff
import Mathlib.Data.Fintype.BigOperators

/-! # Executable functionality test for Berstel's normalized tables

Source: Berstel, *Transductions and Context-Free Languages*, electronic edition,
<http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>, IV.1.
-/

@[expose] public section

namespace Cslib.Automata.LetterTransducer

open Finset

variable {Q A B : Type*}

/-- In the source's normalized matrix model, the table is trim, there is
one final exit distinct from the initial state, and only the empty input
can additionally accept at the initial state. No transition enters the
initial state or leaves the exit. `final start` records whether the empty
input accepts with the empty output.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, p. 84. -/
def Table.Normalized (T : Table Q A B) : Prop := T.Trim ∧ ∃ exit : Q,
  exit ≠ T.start ∧ T.final exit = true ∧
    (∀ q, T.final q = true → q = exit ∨ q = T.start) ∧
    (∀ p a, T.edge p a T.start = ∅) ∧ ∀ a q, T.edge exit a q = ∅

private theorem no_nonempty_into_start {T : Table Q A B}
    (hn : ∀ p a, T.edge p a T.start = ∅) {w : List A} {p : Q} {v : List B}
    (h : T.Produces p T.start w v) : w = [] := by
  induction w generalizing p v with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨r, u, z, hu, ht, _⟩ := (T.produces_cons ..).1 h
    obtain rfl := ih ht
    have hr := ((T.produces_nil ..).1 ht).1
    subst r
    rw [hn] at hu
    exact (Finset.notMem_empty _ hu).elim

/-- Functionality of the accepted graph is equivalent to single-valuedness
of all entries in the normalized table. For nonempty input, all accepting
paths end at the one designated exit; the empty-input fiber is already
empty or a singleton by the identity path rule.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Proposition 1.1, p. 84. -/
theorem Table.functional_iff_entryFunctional {T : Table Q A B} (hT : T.Normalized) :
    T.Functional ↔ T.EntryFunctional := by
  constructor
  · exact T.entryFunctional_of_functional hT.1
  · intro h w v v' p q hp hq hx hy
    obtain ⟨e, _, _, hfinal, hn, _⟩ := hT.2
    by_cases hw : w = []
    · subst w
      exact ((T.produces_nil ..).1 hx).2.trans ((T.produces_nil ..).1 hy).2.symm
    · rcases hfinal p hp with rfl | rfl
      · rcases hfinal q hq with rfl | rfl
        · exact h _ _ _ _ _ hx hy
        · exact (hw (no_nonempty_into_start hn hy)).elim
      · exact (hw (no_nonempty_into_start hn hx)).elim

/-- Enumerate all input words of length at most the given bound, including
one empty word even when the alphabet is empty.

Derived here as the finite search space of the bounded test.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2. -/
def wordsUpTo [Fintype A] [DecidableEq A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 => insert [] (univ.biUnion fun a => (wordsUpTo n).image (a :: ·))

/-- The enumeration contains precisely words up to the indicated length.

Derived here by induction on the bound.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2. -/
theorem mem_wordsUpTo_iff [Fintype A] [DecidableEq A] (n : ℕ) (w : List A) :
    w ∈ (wordsUpTo n : Finset (List A)) ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [wordsUpTo]
  | succ n ih => cases w <;> simp [wordsUpTo, ih]

variable [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [DecidableEq B]

/-- The executable test: for every state pair and every enumerated input
up to the cutoff, compute the finite output set and reject if it has at
least two distinct elements. This is not a test for unique paths.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2. -/
def Table.checkEntries (T : Table Q A B) : Bool :=
  decide (∀ p q : Q, ∀ w ∈ (wordsUpTo (cutoff (Fintype.card Q)) : Finset (List A)),
    (T.outputs p q w).card ≤ 1)

/-- The finite Boolean test decides single-valuedness between every pair
of endpoints. No trim or normalization assumption is needed for this
entrywise statement.

Derived here by exact finite enumeration and the cutoff theorem.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2. -/
theorem Table.checkEntries_iff (T : Table Q A B) :
    T.checkEntries = true ↔ T.EntryFunctional := by
  rw [checkEntries, decide_eq_true_eq]
  constructor
  · intro h
    apply T.entryFunctional_of_short
    intro p q w v v' hw hv hv'
    exact card_le_one.mp (h p q w ((mem_wordsUpTo_iff _ _).2 hw))
      v ((T.mem_outputs_iff ..).2 hv) v' ((T.mem_outputs_iff ..).2 hv')
  · intro h p q w _
    apply card_le_one.mpr
    intro v hv v' hv'
    exact h p q w v v' ((T.mem_outputs_iff ..).1 hv) ((T.mem_outputs_iff ..).1 hv')

/-- The Boolean test decides functionality of a normalized matrix table.
Its executable content is `checkEntries`, with no `Classical.decEq` or
choice in the code; normalization is a correctness premise, not a
hypothesis added to the source's normalized-table theorem.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Proposition 1.1 and Theorem 1.2. -/
theorem Table.checkEntries_iff_functional {T : Table Q A B} (hT : T.Normalized) :
    T.checkEntries = true ↔ T.Functional :=
  T.checkEntries_iff.trans (functional_iff_entryFunctional hT).symm

/-- Functionality of a normalized table is decidable by finite search.
The executable branch test is the same Boolean function for every table.

Derived here from the Boolean specification.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2. -/
def Table.decFunctional {T : Table Q A B} (hT : T.Normalized) : Decidable T.Functional :=
  decidable_of_iff (T.checkEntries = true) (checkEntries_iff_functional hT)

end Cslib.Automata.LetterTransducer
