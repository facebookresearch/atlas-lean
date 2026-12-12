/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Pomset.Automaton
import CSLibExt.Computability.Automata.Pomset.Grammar
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Basic

/-! # Pomset products and fork–join traces -/

namespace Cslib.Pomset.Test

-- A quotient must identify renamings of events, in particular the swap of two parallel leaves.
example : par (atom true) (atom false) = par (atom false) (atom true) := par_comm _ _

-- The parallel product of two single events is not a word. The sequential product of those
-- same events is a word, so erasing order in favor of a multiset or linearization is unsound.
private def leaf (a : Bool) : LabeledOrder Bool := ⟨Fin 1, fun _ => a⟩

private theorem not_word_parallel : ¬ ∃ w : List Bool, ofWord w = par (atom true) (atom false) := by
  intro h
  have total := ((exists_word_iff ((leaf true).par (leaf false))).mp h).2
  rcases total (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) with h | h
  · exact Sum.not_inl_le_inr h
  · exact Sum.not_inr_le_inl h

example : seq (atom true) (atom false) ≠ par (atom true) (atom false) := by
  have hw : ∃ w : List Bool, ofWord w = seq (atom true) (atom false) := by
    apply (exists_word_iff ((leaf true).seq (leaf false))).mpr
    constructor
    · exact (inferInstance : Finite (Fin 1 ⊕ Fin 1))
    · change ∀ i j : Lex (Fin 1 ⊕ Fin 1), i ≤ j ∨ j ≤ i
      exact fun i j => le_total i j
  intro he
  exact not_word_parallel (he ▸ hw)

-- The join uses the branch roots 0 and 1 (not their common final state 2).
private def A : PA (Fin 4) Bool where
  final := {2, 3}
  delta _ _ := 2
  gamma _ r s := if r = 0 ∧ s = 1 then 3 else 0

example : par (atom true) (atom false) ∈ A.language 0 := by
  refine ⟨3, by simp [A], ?_⟩
  exact .fork 0 (.letter 0 true) (by simp [A]) (.letter 1 false) (by simp [A])

-- The empty trace starts and ends at the very same state, regardless of finality.
example : A.Trace 1 (empty : Pom Bool) 1 := .empty 1

-- Both kinds of star contain the empty pomset, even for the empty language; they do not
-- require a positive repetition count.
example : (empty : Pom Bool) ∈ (Expr.star .zero).denote :=
  Set.mem_iUnion.mpr ⟨0, rfl⟩

example : (empty : Pom Bool) ∈ (Expr.parallelStar .zero).denote :=
  Set.mem_iUnion.mpr ⟨0, rfl⟩

-- An infinite PA can have finite support at every state. All forks here die, and no letter
-- changes a state. The only possible proper dependency of any state is the sink.
private def idle : PA ℕ Bool := ⟨{1}, fun q _ => q, fun _ _ _ => 0⟩

example : idle.FinitelySupported 0 := by
  intro q
  apply ((Set.finite_singleton q).insert (0 : ℕ)).subset
  intro r hr
  have aux : ∀ {x y : ℕ}, idle.Depends 0 x y → x = 0 ∨ x = y := by
    intro x y h
    induction h with
    | refl => exact Or.inr rfl
    | tail _ step ih =>
      rcases ih with h | rfl
      · exact Or.inl h
      · cases step with
        | letter => exact Or.inr rfl
        | join => exact Or.inl rfl
        | left _ _ _ ne => exact False.elim (ne rfl)
        | right _ _ _ ne => exact False.elim (ne rfl)
  simpa using aux hr

-- A grammar production with a genuinely parallel right-hand side.
private def G : Grammar Unit Bool := ⟨(), {(((), .par (.letter true) (.letter false)))}⟩

example : par (atom true) (atom false) ∈ G.language := by
  apply Grammar.Derives.rule (t := .par (.letter true) (.letter false))
  · exact Finset.mem_singleton_self _
  · exact .par (.letter true) (.letter false)

end Cslib.Pomset.Test
