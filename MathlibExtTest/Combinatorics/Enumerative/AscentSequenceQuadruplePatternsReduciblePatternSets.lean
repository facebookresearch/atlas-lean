/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.Sublists
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsReduciblePatternSets
import MathlibExt.Combinatorics.Enumerative.MotzkinNumber

/-!
# Tests for reducible pattern sets

Each of the 36 reductions transfers avoidance membership for both ascent variants.
Concrete examples distinguish strict and weak ascent sequences and show that the exclusions matter.

## References

* David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
  Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80, Theorem 3.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace AscentSequenceQuadruplePatternsReduciblePatternSets

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted (IsAscentSeq wordAscents)

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [1, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1], [1, 0, 1]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1]}, {[0, 0, 1], [1, 0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [1, 0, 2]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1], [1, 0, 2]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1]}, {[0, 0, 1], [1, 0, 2]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [2, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1], [2, 0, 1]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1]}, {[0, 0, 1], [2, 0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 1], [1, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 1], [1, 0, 1]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 1]}, {[0, 1, 1], [1, 0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 1], [1, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 1], [1, 1, 0]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 1]}, {[0, 1, 1], [1, 1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 1, 2], [1, 0, 2]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 2], [1, 0, 2]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 2]}, {[0, 1, 2], [1, 0, 2]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 1, 2], [1, 2, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 2], [1, 2, 0]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 2]}, {[0, 1, 2], [1, 2, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 2, 1], [2, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 2, 1], [2, 0, 1]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 2, 1]}, {[0, 2, 1], [2, 0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 2, 1], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 2, 1], [2, 1, 0]}
      n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 2, 1]}, {[0, 2, 1], [2, 1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 0], [0, 0, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 0], [0, 0, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 0], [0, 0, 1], [1, 0, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 0],
      [0, 0, 1], [1, 0, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 0], [0, 0, 1]}, {[0, 0, 0], [0, 0, 1], [1,
      0, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 0], [0, 1, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 1], [1, 0, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 0],
      [0, 1, 1], [1, 0, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 0], [0, 1, 1]}, {[0, 0, 0], [0, 1, 1], [1,
      0, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 0], [0, 1, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 1], [2, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 0],
      [0, 1, 1], [2, 0, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 0], [0, 1, 1]}, {[0, 0, 0], [0, 1, 1], [2,
      0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 0], [0, 1, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 1], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 0],
      [0, 1, 1], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 0], [0, 1, 1]}, {[0, 0, 0], [0, 1, 1], [2,
      1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 0], [0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 2], [2, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 0],
      [0, 1, 2], [2, 0, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 0], [0, 1, 2]}, {[0, 0, 0], [0, 1, 2], [2,
      0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 0], [0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 0, 0], [0, 1, 2], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 0],
      [0, 1, 2], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 0], [0, 1, 2]}, {[0, 0, 0], [0, 1, 2], [2,
      1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 0], [0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 0], [0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 0], [0, 2, 1], [1, 0, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 0],
      [0, 2, 1], [1, 0, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 0], [0, 2, 1]}, {[0, 0, 0], [0, 2, 1], [1,
      0, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0], [0, 2, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [0, 1, 0], [0, 2, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [0,
      2, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0], [1, 0, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [0, 1, 0], [1, 0, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [1,
      0, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0], [1, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [0, 1, 0], [1, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [1,
      1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0], [1, 2, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [0, 1, 0], [1, 2, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [1,
      2, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 0], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [0, 1, 0], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [2,
      1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 1]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 1], [0, 2, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [0, 1, 1], [0, 2, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 1]}, {[0, 0, 1], [0, 1, 1], [0,
      2, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 2], [0, 2, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [0, 1, 2], [0, 2, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 2]}, {[0, 0, 1], [0, 1, 2], [0,
      2, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [1, 1, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [1, 1, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [1, 1, 0], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [1, 1, 0], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [1, 1, 0]}, {[0, 0, 1], [1, 1, 0], [2,
      1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [1, 2, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [1, 2, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [1, 2, 0], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 0, 1],
      [1, 2, 0], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [1, 2, 0]}, {[0, 0, 1], [1, 2, 0], [2,
      1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 1, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 1, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 1, 1], [1, 0, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 1, 1], [1, 0, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 1, 1]}, {[0, 1, 0], [0, 1, 1], [1,
      0, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 1, 2], [1, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 1, 2], [1, 0, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 1, 2]}, {[0, 1, 0], [0, 1, 2], [1,
      0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 1, 2], [2, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 1, 2], [2, 0, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 1, 2]}, {[0, 1, 0], [0, 1, 2], [2,
      0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1], [1, 0, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 2, 1], [1, 0, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1,
      0, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1], [1, 0, 1]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 2, 1], [1, 0, 1]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1,
      0, 1]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1], [1, 0, 2]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 2, 1], [1, 0, 2]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1,
      0, 2]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1], [1, 1, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 2, 1], [1, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1,
      1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 1, 0], [0, 2, 1]} n) :
    w ∈ ascentAvoiders {[0, 1, 0], [0, 2, 1], [1, 2, 0]} n ∧ w ∈ weakAscentAvoiders {[0, 1, 0],
      [0, 2, 1], [1, 2, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1,
      2, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 1], [0, 1, 2]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 1], [0, 1, 2]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 1], [0, 1, 2], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders
      {[0, 0, 1], [0, 1, 1], [0, 1, 2], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 1], [0, 1, 2]}, {[0, 0, 1], [0,
      1, 1], [0, 1, 2], [2, 1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 1], [1, 0, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 1], [1, 0, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 1], [1, 0, 0], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders
      {[0, 0, 1], [0, 1, 1], [1, 0, 0], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 1], [1, 0, 0]}, {[0, 0, 1], [0,
      1, 1], [1, 0, 0], [2, 1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example (n : ℕ) (w : List ℕ) (ha : w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 2], [1, 0, 0]} n)
    (hw : w ∈ weakAscentAvoiders {[0, 0, 1], [0, 1, 2], [1, 0, 0]} n) :
    w ∈ ascentAvoiders {[0, 0, 1], [0, 1, 2], [1, 0, 0], [2, 1, 0]} n ∧ w ∈ weakAscentAvoiders
      {[0, 0, 1], [0, 1, 2], [1, 0, 0], [2, 1, 0]} n := by
  obtain ⟨h, h'⟩ := reducible_pattern_sets ({[0, 0, 1], [0, 1, 2], [1, 0, 0]}, {[0, 0, 1], [0,
      1, 2], [1, 0, 0], [2, 1, 0]}) (by simp) n
  exact ⟨h.symm ▸ ha, h'.symm ▸ hw⟩

example : [0, 0, 2, 0] ∈ weakAscentAvoiders {[0, 1, 2], [1, 0, 2]} 4 ∧
    [0, 0, 2, 0] ∈ weakAscentAvoiders {[0, 1, 2], [1, 2, 0]} 4 := by
  have hw : [0, 0, 2, 0] ∈ weakAscentAvoiders {[0, 1, 2]} 4 := by
    refine ⟨rfl, by unfold IsWeakAscentSeq; decide, ?_⟩
    have h : ∀ s ∈ ([0, 0, 2, 0] : List ℕ).sublistsLen 3,
        ¬ (∀ i < 3, ∀ j < 3, s.getD i 0 < s.getD j 0 ↔
          ([0, 1, 2] : List ℕ).getD i 0 < ([0, 1, 2] : List ℕ).getD j 0) := by decide
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    rintro ⟨s, hs, hl, ho⟩
    exact h s (List.mem_sublistsLen.mpr ⟨hs, hl⟩) ho
  have h := (reducible_pattern_sets
    ({[0, 1, 2]}, {[0, 1, 2], [1, 0, 2]}) (by simp) 4).2
  have h' := (reducible_pattern_sets
    ({[0, 1, 2]}, {[0, 1, 2], [1, 2, 0]}) (by simp) 4).2
  exact ⟨h.symm ▸ hw, h'.symm ▸ hw⟩

example : IsWeakAscentSeq [0, 0, 2, 0] ∧ ¬ IsAscentSeq [0, 0, 2, 0] := by
  constructor
  · unfold IsWeakAscentSeq
    decide
  · intro h
    have := h.2 2 (by decide)
    norm_num [wordAscents] at this

example : ContainsPattern [0, 1, 0, 1] [0, 0, 1] ∧
    ContainsPattern [0, 1, 0, 1] [1, 0, 1] := by
  constructor
  · exact ⟨[0, 0, 1], by decide, rfl, by decide⟩
  · exact ⟨[1, 0, 1], by decide, rfl, by decide⟩

end AscentSequenceQuadruplePatternsReduciblePatternSets

end MathlibExtTest.Combinatorics.Enumerative
