/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.Sublists
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass206

/-!
# Tests for weak-ascent Wilf equivalence in Class 206

Length-five words distinguish the four avoidance conditions. A weakly increasing word that
violates a weak-ascent bound is excluded from every family. The equivalence theorem also gives
equalities between the second, third and fourth length-five counts, exercising all three
components of its conclusion.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 10 (`integers-2025-A80-thm-10`).
-/

namespace
  MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass206

open MetaMathlibExt

private abbrev aPatterns : Finset (List ℕ) :=
  {[1, 0, 0], [1, 0, 2], [1, 2, 0], [2, 1, 0]}

private abbrev bPatterns : Finset (List ℕ) :=
  {[1, 0, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]}

private abbrev cPatterns : Finset (List ℕ) :=
  {[1, 0, 1], [1, 0, 2], [1, 2, 0], [2, 1, 0]}

private abbrev dPatterns : Finset (List ℕ) :=
  {[1, 0, 2], [1, 1, 0], [1, 2, 0], [2, 1, 0]}

example : [0, 0, 2, 0, 2] ∈ weakAscentAvoiders aPatterns 5 ∧
    [0, 0, 2, 0, 2] ∉ weakAscentAvoiders cPatterns 5 ∧
    [0, 0, 2, 1, 0] ∈ weakAscentAvoiders bPatterns 5 ∧
    [0, 0, 2, 1, 0] ∉ weakAscentAvoiders cPatterns 5 ∧
    [0, 0, 2, 2, 1] ∈ weakAscentAvoiders cPatterns 5 ∧
    [0, 0, 2, 2, 1] ∉ weakAscentAvoiders dPatterns 5 ∧
    [0, 0, 2, 0, 0] ∈ weakAscentAvoiders dPatterns 5 ∧
    [0, 0, 2, 0, 0] ∉ weakAscentAvoiders aPatterns 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [weakAscentAvoiders, Set.mem_ofPred_eq, IsWeakAscentSeq, ContainsPattern,
      ← List.mem_sublists]
    simp only [aPatterns, bPatterns, cPatterns, dPatterns, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    decide

example : [0, 2, 2, 2, 2] ∉ weakAscentAvoiders aPatterns 5 ∧
    [0, 2, 2, 2, 2] ∉ weakAscentAvoiders bPatterns 5 ∧
    [0, 2, 2, 2, 2] ∉ weakAscentAvoiders cPatterns 5 ∧
    [0, 2, 2, 2, 2] ∉ weakAscentAvoiders dPatterns 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro h
    have hb : 2 ≤ 1 := h.2.1.2 1 (by decide)
    exact (by decide : ¬ (2 ≤ 1)) hb

example : (weakAscentAvoiders bPatterns 5).ncard = (weakAscentAvoiders cPatterns 5).ncard ∧
    (weakAscentAvoiders cPatterns 5).ncard = (weakAscentAvoiders dPatterns 5).ncard := by
  obtain ⟨hab, hac, had⟩ := weakAscent_wilf_class206 5
  exact ⟨hab.symm.trans hac, hac.symm.trans had⟩

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass206
