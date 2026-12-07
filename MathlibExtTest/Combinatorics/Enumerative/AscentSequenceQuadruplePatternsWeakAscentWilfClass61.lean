/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass61
import Mathlib.Data.List.Sublists

/-!
# Tests for weak-ascent Wilf equivalence in Class 61

The two avoidance families differ on words of length five, and the theorem equates their
cardinalities at that length. Additional words exercise the weak-ascent bound with gaps
between the positive entries.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80, Theorem 6.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass61

open MetaMathlibExt

private abbrev leftPatterns : Finset (List ℕ) :=
  {[0, 1, 0], [0, 1, 1], [1, 0, 2], [2, 0, 1]}
private abbrev rightPatterns : Finset (List ℕ) :=
  {[0, 1, 0], [0, 1, 1], [1, 2, 0], [2, 0, 1]}

private instance (w p : List ℕ) : Decidable (ContainsPattern w p) :=
  decidable_of_iff
    (∃ s ∈ w.sublistsLen p.length, ∀ i < p.length, ∀ j < p.length,
      s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0)
    (by simp [ContainsPattern, List.mem_sublistsLen, and_assoc])
private theorem distinct_members :
    [0, 0, 2, 3, 1] ∈ weakAscentAvoiders leftPatterns 5 ∧
      [0, 0, 2, 3, 1] ∉ weakAscentAvoiders rightPatterns 5 ∧
      [0, 0, 2, 1, 3] ∈ weakAscentAvoiders rightPatterns 5 ∧
      [0, 0, 2, 1, 3] ∉ weakAscentAvoiders leftPatterns 5 := by
  have ha : IsWeakAscentSeq [0, 0, 2, 3, 1] := by unfold IsWeakAscentSeq; decide
  have hb : IsWeakAscentSeq [0, 0, 2, 1, 3] := by unfold IsWeakAscentSeq; decide
  simp only [weakAscentAvoiders, Set.mem_ofPred_eq, ha, hb]
  decide

example : weakAscentAvoiders leftPatterns 5 ≠ weakAscentAvoiders rightPatterns 5 ∧
    (weakAscentAvoiders leftPatterns 5).ncard = (weakAscentAvoiders rightPatterns 5).ncard := by
  refine ⟨?_, weakAscent_wilf_class61 5⟩
  intro he
  exact distinct_members.2.1 (he ▸ distinct_members.1)

example :
    [0, 0, 0, 2, 4, 1] ∈ weakAscentAvoiders leftPatterns 6 ∧
      [0, 0, 0, 2, 1, 4] ∈ weakAscentAvoiders rightPatterns 6 := by
  have ha : IsWeakAscentSeq [0, 0, 0, 2, 4, 1] := by unfold IsWeakAscentSeq; decide
  have hb : IsWeakAscentSeq [0, 0, 0, 2, 1, 4] := by unfold IsWeakAscentSeq; decide
  simp only [weakAscentAvoiders, Set.mem_ofPred_eq, ha, hb]
  decide

example : ¬ IsWeakAscentSeq [0, 0, 2, 1, 4] := by
  unfold IsWeakAscentSeq
  decide

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass61
