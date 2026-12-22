/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.PiecewiseTestable

/-!
# Tests for piecewise testability
-/

open Language Cslib.Language Cslib.Language.StraubingTherien

-- Both occurrences of the mark matter. There are letters before, between, and after them.
example : [true, false, true, false, true] ∈ subwordProduct [false, false] ∧
    ¬ ([false, false] : List Bool).IsInfix [true, false, true, false, true] := by
  rw [← subwordTest_eq_subwordProduct]
  change List.Sublist _ _ ∧ ¬ List.IsInfix _ _
  decide

-- Reversing two different marks, or losing a repeated mark, cannot pass the test.
example : [true, false] ∉ subwordProduct [false, true] ∧ [true] ∉ subwordTest [true, true] := by
  rw [← subwordTest_eq_subwordProduct]
  change ¬ List.Sublist _ _ ∧ ¬ List.Sublist _ _
  decide

-- A zero-mark product may have an empty final factor. An internal empty factor annihilates
-- the whole marked product, even with nonempty factors on both ends.
example : MarkedProduct (levelZero Bool : Set (Language Bool))
      ((⊤ : Language Bool) * ({[true]} * (0 * ({[false]} * ⊤)))) ∧
    [] ∉ ((⊤ : Language Bool) * ({[true]} * (0 * ({[false]} * ⊤)))) := by
  constructor
  · exact .mark true BooleanSubalgebra.top_mem
      (.mark false BooleanSubalgebra.bot_mem (.gap BooleanSubalgebra.top_mem))
  · simp

-- Over the empty alphabet the zero-mark atom accepts the only word; level zero really does
-- include both extremes, and the empty language and {ε} remain distinct at level one.
example : subwordTest ([] : List Empty) = 1 ∧
    (0 : Language Empty) ∈ levelZero Empty ∧ (1 : Language Empty) ∈ levelOne Empty ∧
    (0 : Language Empty) ≠ 1 := by
  refine ⟨Language.ext (fun w => ?_), BooleanSubalgebra.bot_mem, ?_, ?_⟩
  · obtain rfl := List.eq_nil_ofIsEmpty w
    exact iff_of_true (List.Sublist.refl _) Language.nil_mem_one
  · rw [levelOne_eq_closure_range_subwordTest]
    exact singleton_mem_closure_range_subwordTest []
  · intro h
    exact Language.notMem_zero [] (h ▸ Language.nil_mem_one)

-- Finite unions may mix ε and nonempty words; here the resulting language is not a
-- subword test, since it rejects an extension of a word that it accepts.
example : let K : Language Bool := {[], [false, true]}
    K ∈ piecewiseTestable Bool ∧ [false, true] ∈ K ∧ [false, true, true] ∉ K := by
  refine ⟨mem_piecewiseTestable_of_finite ((Set.finite_singleton [false, true]).insert []), ?_, ?_⟩
  · exact Or.inr rfl
  · change ¬ ([false, true, true] = [] ∨ [false, true, true] = [false, true])
    decide

-- A genuine union at level one-half, built from two differently marked products. On Bool
-- it detects exactly the nonempty words, not just the two one-letter words.
example : let K := subwordProduct [false] ⊔ subwordProduct [true]
    K ∈ levelHalf Bool ∧ ∀ w : List Bool, w ∈ K ↔ w ≠ [] := by
  refine ⟨sup_mem_supClosure ?_ ?_, ?_⟩
  · exact MarkedProduct.mark false BooleanSubalgebra.top_mem (.gap BooleanSubalgebra.top_mem)
  · exact MarkedProduct.mark true BooleanSubalgebra.top_mem (.gap BooleanSubalgebra.top_mem)
  · intro w
    simp only [← subwordTest_eq_subwordProduct]
    change ([false].Sublist w ∨ [true].Sublist w) ↔ w ≠ []
    cases w with
    | nil => decide
    | cons b t => cases b <;> simp

-- Over an infinite alphabet a finite Boolean expression cannot isolate ε: outside finitely
-- many letters, its answers on [a] and [] agree. Thus the finite-alphabet premise matters.
example : (1 : Language ℕ) ∉ piecewiseTestable ℕ := by
  classical
  intro h
  have agree {L : Language ℕ} (hL : L ∈ BooleanSubalgebra.closure (Set.range subwordTest)) :
      ∃ s : Finset ℕ, ∀ a ∉ s, ([a] ∈ L ↔ [] ∈ L) := by
    induction hL using BooleanSubalgebra.closure_bot_sup_induction with
    | mem _ hv =>
      obtain ⟨v, rfl⟩ := hv
      cases v with
      | nil => exact ⟨∅, fun _ _ => iff_of_true (List.nil_sublist _) (List.nil_sublist _)⟩
      | cons b v =>
        refine ⟨{b}, fun a ha => iff_of_false (fun hh => ha ?_) (by intro hh; cases hh)⟩
        simpa [eq_comm] using List.mem_of_cons_sublist hh
    | bot => exact ⟨∅, fun a _ => iff_of_false (notMem_zero [a]) (notMem_zero [])⟩
    | sup K _ L _ ihK ihL =>
      obtain ⟨s, hs⟩ := ihK
      obtain ⟨t, ht⟩ := ihL
      refine ⟨s ∪ t, fun a ha => ?_⟩
      exact or_congr (hs a fun h => ha (Finset.mem_union_left t h))
        (ht a fun h => ha (Finset.mem_union_right s h))
    | compl _ _ ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s, fun a ha => not_congr (hs a ha)⟩
  obtain ⟨s, hs⟩ := agree h
  obtain ⟨a, ha⟩ := s.exists_notMem
  simpa using (hs a ha).mpr nil_mem_one
