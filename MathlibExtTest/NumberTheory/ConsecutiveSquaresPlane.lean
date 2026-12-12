/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.NumberTheory.ConsecutiveSquaresPlane

open MetaMathlibExt

-- The odd-span family in the plane of the 3-4-5 solution.
example :
    ∃ f : ℕ → ℤ × ℤ × ℤ, Function.Injective f ∧
      ∀ n, SoCSEq (f n).1 (f n).2.1 (f n).2.2 ∧
        -(f n).1 + 3 * (f n).2.1 - 2 * (f n).2.2 = 0 ∧ Odd ((f n).2.2 - (f n).1) := by
  obtain ⟨f, hinj, hf⟩ := soCS_infinite_family_plane 2 4 5 isSoCSSolution_two_four_five
  refine ⟨f, hinj, fun n => ?_⟩
  obtain ⟨heq, hplane, hparity, -⟩ := hf n
  refine ⟨heq, ?_, ?_⟩
  · linear_combination hplane
  · simpa [Int.odd_iff, Int.ModEq] using hparity

-- A solution of span 52 exercises the even-span case: the triples have even span and `x ≠ z`,
-- so they are off the diagonal, and in the plane their coordinates are pairwise distinct.
example :
    ∃ f : ℕ → ℤ × ℤ × ℤ, Function.Injective f ∧
      ∀ n, Even ((f n).2.2 - (f n).1) ∧
        (f n).1 ≠ (f n).2.1 ∧ (f n).1 ≠ (f n).2.2 ∧ (f n).2.1 ≠ (f n).2.2 := by
  have h : IsSoCSSolution 11 50 63 := by norm_num [IsSoCSSolution, SoCSEq]
  obtain ⟨f, hinj, hf⟩ := soCS_infinite_family_plane 11 50 63 h
  refine ⟨f, hinj, fun n => ?_⟩
  obtain ⟨-, hplane, hparity, hxz⟩ := hf n
  have hplane' : -13 * (f n).1 + 52 * (f n).2.1 - 39 * (f n).2.2 = 0 := by
    linear_combination hplane
  refine ⟨by simpa [Int.even_iff, Int.ModEq] using hparity, ?_, hxz, ?_⟩ <;> omega

-- The plane of the span-52 solution also holds triples off the diagonal: (24, -15, -28)
-- satisfies the four conditions of the theorem (the equation, the plane, the parity and x ≠ z).
example :
    ∃ t : ℤ × ℤ × ℤ, t.1 ≠ t.2.2 ∧ SoCSEq t.1 t.2.1 t.2.2 ∧
      (50 - 63) * t.1 + (63 - 11) * t.2.1 + (11 - 50) * t.2.2 = 0 ∧
      t.2.2 - t.1 ≡ 63 - 11 [ZMOD 2] :=
  ⟨(24, -15, -28), by norm_num [SoCSEq, Int.ModEq]⟩

section

attribute [local irreducible] IsSoCSSolution SoCSEq

private theorem parameter_two_four_five :
    (3 * (4 - 5) ^ 2 * (12 * (4 - 2) ^ 2 * (5 - 4) ^ 2 - (2 - 2 * 4 + 5) ^ 4) : ℤ) = 141 := by
  norm_num

-- The first solution gives 141, between 11² and 12².
example : 0 < (141 : ℤ) ∧ ¬ IsSquare (141 : ℤ) := by
  norm_num

-- Here the second gap is two, so the Pell parameter is four times the discriminant.
example :
    (3 * (12 - 14) ^ 2 * (12 * (12 - 9) ^ 2 * (14 - 12) ^ 2 - (9 - 2 * 12 + 14) ^ 4) : ℤ) =
      5172 ∧ ¬ IsSquare (5172 : ℤ) := by
  norm_num

-- The equal-gap triple (1, 2, 3) does not satisfy the sum-of-consecutive-squares equation.
-- Its parameter is 36, so the nonsquare conclusion cannot hold for every increasing triple.
example : IsSquare
    (3 * (2 - 3) ^ 2 * (12 * (2 - 1) ^ 2 * (3 - 2) ^ 2 - (1 - 2 * 2 + 3) ^ 4) : ℤ) := by
  norm_num

example : 0 < (141 : ℤ) ∧ ¬ IsSquare (141 : ℤ) := by
  simpa only [parameter_two_four_five] using
    soCS_pell_param_pos_nonsquare (a := 2) (b := 4) (c := 5) (h := isSoCSSolution_two_four_five)

end
