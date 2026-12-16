/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LinearChordBubbles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The nested diagram on four vertices has a single short chord in the middle.
-- Its two bubbles are singletons at the opposite ends of the line.
example : IsLinearChordDiagram 2 Fin.rev ∧ IsBubble (n := 2) Fin.rev 0 1 ∧
    IsBubble (n := 2) Fin.rev 3 1 ∧ ¬IsBubble (n := 2) Fin.rev 0 2 := by decide

example : bubbleCount 0 0 = 0 ∧ bubbleCount 2 0 = 0 := by decide +kernel

-- Six vertices give a nonintegral mean, testing the rational division.
example : (∑ p ∈ Finset.Icc 1 (6 : ℕ), (p : ℚ) * bubbleCount 3 p) /
    (∑ p ∈ Finset.Icc 1 (6 : ℕ), (bubbleCount 3 p : ℚ)) = 20 / 7 := by
  convert mean_bubble_size 3 (by decide) using 1
  norm_num

-- The first admissible case includes the four-vertex bubble in the crossing diagram.
example : (∑ p ∈ Finset.Icc 1 (4 : ℕ), (p : ℚ) * bubbleCount 2 p) = 6 := by decide +kernel

-- With four chords both factors in the denominator contribute.
example : (∑ p ∈ Finset.Icc 1 (8 : ℕ), (p : ℚ) * bubbleCount 4 p) = 630 := by
  convert sum_mul_bubbleCount 4 (by decide) using 1
  norm_num [Nat.factorial]

-- The size-one and size-four bubbles already account for the whole first moment.
example : (∑ p ∈ Finset.Icc 1 (2 * 2 : ℕ), (bubbleCount 2 p : ℚ)) = 3 := by
  have hIcc : Finset.Icc 1 (2 * 2) = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hw := sum_mul_bubbleCount 2 (by decide)
  rw [hIcc] at hw ⊢
  norm_num [Finset.sum_insert, Nat.factorial, bubbleCount_two_one, bubbleCount_two_four] at hw ⊢
  have h₂ : (0 : ℚ) ≤ bubbleCount 2 2 := Nat.cast_nonneg _
  have h₃ : (0 : ℚ) ≤ bubbleCount 2 3 := Nat.cast_nonneg _
  linarith

-- Evaluate the total for eight vertices via the closed formula rather than enumerating diagrams.
example : (∑ p ∈ Finset.Icc 1 (8 : ℕ), (bubbleCount 4 p : ℚ)) = 165 := by
  convert sum_bubbleCount (n := 4) (hn := by decide) using 1
  norm_num [Nat.factorial]
