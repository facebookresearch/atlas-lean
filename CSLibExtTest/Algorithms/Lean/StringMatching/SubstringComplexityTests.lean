/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.SubstringComplexity

/-! Examples of overlapping windows, sharp single edits and a fractional deletion gain. -/

namespace Cslib.CombinatoricsOnWords.Tests

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

-- Positive widths on the empty word all have density zero, while its width-zero window exists.
example : (substringComplexity ([] : List ℕ)).val = 0 ∧
    distinctSubstringCount ([] : List ℕ) 0 = 1 := by
  simp only [substringComplexity_eq_max, distinctSubstringCount_eq_card, maxSubstringDensity, kmers]
  decide +kernel

-- Three occurrences of 00 in 0000 contribute just one substring value.
example : distinctSubstringCount ([0, 0, 0, 0] : List ℕ) 2 = 1 := by
  rw [distinctSubstringCount_eq_card]; decide

-- Substituting or inserting one letter attains additive gain one and factor two.
example : (substringComplexity ([0, 0, 0, 0] : List ℕ)).val = 1 ∧
    (substringComplexity ([0, 0, 0] : List ℕ)).val = 1 ∧
    (substringComplexity ([0, 0, 0, 1] : List ℕ)).val = 2 := by
  have a := substringComplexity_unary_append (by decide : (0 : ℕ) ≠ 1) (n := 4) (by decide)
  have b := substringComplexity_unary_append (by decide : (0 : ℕ) ≠ 1) (n := 3) (by decide)
  exact ⟨a.1, b.1, b.2⟩

-- Removing one zero from inside this binary word *increases* its complexity.
-- The shorter word has seven distinct width-three factors, and 7/3 beats all other widths.
private def left : List ℕ := [0, 0, 0, 1]
private def right : List ℕ := [0, 1, 1, 0, 0]

example : (substringComplexity (left ++ 0 :: right)).val = 2 ∧
    distinctSubstringCount (left ++ right) 3 = 7 ∧
    (substringComplexity (left ++ right)).val = 7 / 3 := by
  simp only [substringComplexity_eq_max, distinctSubstringCount_eq_card, maxSubstringDensity, kmers]
  decide +kernel

example : (substringComplexity (left ++ right)).val <
    3 / 2 * (substringComplexity (left ++ 0 :: right)).val :=
  substringComplexity_delete_lt_three_halves left right 0

-- The m = 1 instance of Akagi–Funakoshi–Inenaga’s deletion family (Theorem 1, pp. 10–11).
-- Width four in the shortened word gives 11/4. The finite ratio 11/8 is below 3/2.
private def suffix : List ℕ := [1, 1, 0] ++ [1, 1, 0] ++ [0, 0, 0] ++ [1, 1, 0]
example : (substringComplexity ([0, 1, 1] ++ 0 :: suffix)).val = 2 ∧
    (substringComplexity ([0, 1, 1] ++ suffix)).val = 11 / 4 := by
  simp only [substringComplexity_eq_max, maxSubstringDensity, kmers]
  decide +kernel

-- The global estimate applies to arbitrary edit distance over an infinite alphabet.
example (X Y : List ℕ) (h : (Algorithms.Lean.editDistance X Y).ret.distance ≤ 3) :
    |(substringComplexity X).val - (substringComplexity Y).val| ≤ 3 :=
  (abs_substringComplexity_sub_le_editDistance X Y).trans (by exact_mod_cast h)

end Cslib.CombinatoricsOnWords.Tests
