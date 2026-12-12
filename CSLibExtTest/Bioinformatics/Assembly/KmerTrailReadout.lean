/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.KmerTrailReadout
meta import CSLibExt.Bioinformatics.Assembly.KmerTrailReadout
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Tests for occurrence-preserving text readout -/

namespace Cslib.Bioinformatics.Assembly.KmerTrailReadout

open DeBruijn (kmers kmerEdge spell)
open KmerTextRepresentation (IsTextRepresentation weight)

private def ac : List Char := ['A', 'C']
private def twoCopies : Multiset (List Char) := ([ac, ac] : List (List Char))

-- Two distinct parallel arc occurrences give two words, not one.
#guard readout [[ac], [ac]] == [ac, ac]
private theorem parallelCover : IsTrailCover 2 twoCopies [[ac], [ac]] := by
  unfold IsTrailCover
  decide

example : IsWordList 2 twoCopies (readout [[ac], [ac]]) :=
  (readout_spec (by decide) parallelCover).1

example : ¬IsTrailCover 2 twoCopies [[ac, ac]] := by
  unfold IsTrailCover
  decide

example : ¬IsTrailCover 2 twoCopies [[ac]] := by
  unfold IsTrailCover
  decide

private theorem word_eq_ac (w : List Char) (hw : 2 ≤ w.length)
    (h : ∀ a ∈ kmers 2 w, a = ac) : w = ac := by
  have hword : IsWordList 2 (kmers 2 w : Multiset (List Char)) [w] := by
    exact ⟨by simpa using hw, by simp⟩
  obtain ⟨hcover, hback⟩ := cover_of_wordList (by decide) hword
  obtain ⟨hne, -, hc⟩ := hcover.1 (kmers 2 w) (by simp)
  have hs : spell (kmers 2 w) = w := by simpa [readout] using hback
  cases he : kmers 2 w with
  | nil => exact (hne he).elim
  | cons a rest =>
    have ha : a = ac := h a (by simp [he])
    cases rest with
    | nil =>
      rw [he, ha] at hs
      simpa [spell] using hs.symm
    | cons b tail =>
      have hb : b = ac := h b (by simp [he])
      rw [he, ha, hb] at hc
      exact (by decide : (kmerEdge ac).2 ≠ (kmerEdge ac).1) (List.isChain_cons_cons.mp hc).1 |>.elim

-- Deduplication cannot be repaired by a different finite set of words in this example.
example (W : Finset (List Char)) : ¬IsTextRepresentation 2 twoCopies W := by
  intro hW
  have hall : ∀ w ∈ W, w = ac := by
    intro w hw
    apply word_eq_ac w (hW.1 w hw)
    intro a ha
    have hm : a ∈ ∑ s ∈ W, (kmers 2 s : Multiset (List Char)) :=
      Multiset.mem_sum.mpr ⟨w, hw, Multiset.mem_coe.mpr ha⟩
    rw [hW.2] at hm
    simpa [twoCopies] using hm
  by_cases he : W.Nonempty
  · obtain ⟨w, hw⟩ := he
    have hm : ac ∈ W := hall w hw ▸ hw
    have heq : W = {ac} := by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨hall x, fun h => h ▸ hm⟩
    exact (by unfold IsTextRepresentation; decide : ¬IsTextRepresentation 2 twoCopies {ac})
      (heq ▸ hW)
  · have heq : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    exact (by unfold IsTextRepresentation; decide : ¬IsTextRepresentation 2 twoCopies ∅)
      (heq ▸ hW)

-- Repeated input labels can have distinct readouts. One copy is part of a longer word.
private def combined : List (List (List Char)) := [[['A', 'A'], ac], [ac]]
private def threeArcs : Multiset (List Char) := ([['A', 'A'], ac, ac] : List (List Char))
#guard readout combined == [['A', 'A', 'C'], ac]
example : IsTextRepresentation 2 threeArcs (readout combined).toFinset :=
  (readout_toFinset_spec (by decide)
    (by unfold IsTrailCover; decide : IsTrailCover 2 threeArcs combined) (by decide)).1

-- At k = 1 all endpoints are empty, while the arc labels still recover the letters and order.
#guard readout [[['A'], ['C'], ['A']]] == [['A', 'C', 'A']]
example : (readout [[['A'], ['C'], ['A']]]).map (kmers 1) = [[['A'], ['C'], ['A']]] :=
  (readout_spec (by decide) (by unfold IsTrailCover; decide :
    IsTrailCover 1 ([['A'], ['C'], ['A']] : List (List Char)) [[['A'], ['C'], ['A']]])).2

example : IsTrailCover 1 (0 : Multiset (List Char)) [] := by
  unfold IsTrailCover
  decide

example : ¬IsTrailCover 1 (0 : Multiset (List Char)) [[]] := by
  unfold IsTrailCover
  decide

-- The converse preserves the order of both words, even when they are equal.
example : IsTrailCover 2 twoCopies ([ac, ac].map (kmers 2)) ∧
    readout ([ac, ac].map (kmers 2)) = [ac, ac] :=
  cover_of_wordList (by decide) (by unfold IsWordList; decide)

private def oneTrail : List (List (List Char)) := [[ac, ['C', 'G']]]
private def twoArcs : Multiset (List Char) := ([ac, ['C', 'G']] : List (List Char))

-- The one-trail cover of AC, CG cannot be beaten by any set representation.
example (W : Finset (List Char)) (hW : IsTextRepresentation 2 twoArcs W) :
    weight (readout oneTrail).toFinset ≤ weight W := by
  apply (readout_minWeight_iff (by decide)
    (by unfold IsTrailCover; decide : IsTrailCover 2 twoArcs oneTrail) (by decide)).2 _ W hW
  intro other h _
  cases other with
  | nil => exact (by unfold IsTrailCover; decide : ¬IsTrailCover 2 twoArcs []).elim h
  | cons a t => simp [oneTrail]

-- Reordering the cover leaves the input multiset the same but changes the word order.
example : IsTrailCover 2 threeArcs [[ac], [['A', 'A'], ac]] := by
  unfold IsTrailCover
  decide

#guard readout [[ac], [['A', 'A'], ac]] == [ac, ['A', 'A', 'C']]

-- Two distinct singleton words are feasible but not optimal when their labels can be joined.
example : ¬(∀ W, IsTextRepresentation 2 twoArcs W →
    weight (readout [[ac], [['C', 'G']]]).toFinset ≤ weight W) := by
  intro h
  have hmin := (readout_minWeight_iff (by decide) (by unfold IsTrailCover; decide :
    IsTrailCover 2 twoArcs [[ac], [['C', 'G']]]) (by decide)).1 h
  have bad := hmin oneTrail (by unfold IsTrailCover; decide) (by decide)
  exact (by decide : ¬([[ac], [['C', 'G']]] : List (List (List Char))).length ≤ oneTrail.length) bad

end Cslib.Bioinformatics.Assembly.KmerTrailReadout
