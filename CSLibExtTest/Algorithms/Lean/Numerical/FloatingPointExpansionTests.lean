/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.FloatingPointExpansion
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-! # Regression tests for nonoverlapping and nonadjacent floating-point expansions -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint

-- A nonzero integer multiple of a grid spacing is at least one spacing from zero.
private theorem grid_le_abs {x : ℚ} {r e : ℤ} (hx : x ≠ 0)
    (he : x = (r : ℚ) * 2 ^ e) : (2 : ℚ) ^ e ≤ |x| := by
  have hr : r ≠ 0 := fun hz => hx (by simpa [hz] using he)
  have hm : (1 : ℤ) ≤ |r| := by
    have hpos := abs_pos.mpr hr
    omega
  have hm' : (1 : ℚ) ≤ |(r : ℚ)| := by exact_mod_cast hm
  have hpos : (0 : ℚ) < (2 : ℚ) ^ e := two_zpow_pos e
  calc
    (2 : ℚ) ^ e = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(r : ℚ)| * 2 ^ e := mul_le_mul_of_nonneg_right hm' hpos.le
    _ = |x| := by simp only [he, abs_mul, abs_of_pos hpos]

private theorem not_nonoverlapping_self {x : ℚ} (hx : x ≠ 0) : ¬ Nonoverlapping x x := by
  unfold Nonoverlapping
  rintro (⟨r, e, he, hlt⟩ | ⟨r, e, he, hlt⟩) <;> exact hlt.not_ge (grid_le_abs hx he)

-- Shewchuk's four-bit example: binary 1100 and -10.1, in decreasing magnitude order.
example : IsNonoverlappingExpansion 4 (19 / 2 : ℚ) [12, -5 / 2] := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    · exact ⟨3, 2, by norm_num, by norm_num⟩
    · exact ⟨-5, -1, by norm_num, by norm_num⟩
  · have h : Nonoverlapping (12 : ℚ) (-5 / 2) := Or.inl ⟨3, 2, by norm_num, by norm_num⟩
    simpa using h

-- Binary 101 and 10 overlap. A spacing greater than 2 for 5 could only be 4, which does not divide 5.
example : ¬ IsNonoverlappingExpansion 4 (7 : ℚ) [5, 2] := by
  intro h
  have hp : Nonoverlapping (5 : ℚ) 2 := (List.pairwise_cons.mp h.2.2).1 2 (by simp)
  have hmono := zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)
  rcases hp with ⟨r, e, he, hlt⟩ | ⟨r, e, he, hlt⟩
  · have hlo : (1 : ℤ) < e := hmono.lt_iff_lt.mp (by norm_num at hlt ⊢; exact hlt)
    have hhi : e < (3 : ℤ) := hmono.lt_iff_lt.mp
      ((grid_le_abs (by norm_num) he).trans_lt (by norm_num))
    have hexp : e = 2 := by omega
    rw [hexp] at he
    norm_num at he
    have : (5 : ℤ) = r * 4 := by exact_mod_cast he
    omega
  · have := hlt.trans_le (grid_le_abs (by norm_num) he)
    norm_num at this

-- Powers of two are floats even at precision one. The components may be signed or zero.
private theorem isFloat_four_one : IsFloat 1 (4 : ℚ) := ⟨1, 2, by norm_num, by norm_num⟩
private theorem isFloat_eight_one : IsFloat 1 (8 : ℚ) := ⟨1, 3, by norm_num, by norm_num⟩

example : IsNonoverlappingExpansion 1 (12 : ℚ) [8, 4] := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [isFloat_four_one, isFloat_eight_one]
  · have h : Nonoverlapping (8 : ℚ) 4 := Or.inl ⟨1, 3, by norm_num, by norm_num⟩
    simpa using h

-- Either doubled component can be the one that overlaps the other.
example : ¬ IsNonadjacentExpansion 1 (12 : ℚ) [8, 4] := by
  intro h
  have he := ((List.pairwise_cons.mp h.2).1 4 (by simp)).2
  exact not_nonoverlapping_self (x := 8) (by norm_num) (by norm_num at he ⊢; exact he)

example : ¬ IsNonadjacentExpansion 1 (12 : ℚ) [4, 8] := by
  intro h
  have he := ((List.pairwise_cons.mp h.2).1 8 (by simp)).1
  exact not_nonoverlapping_self (x := 8) (by norm_num) (by norm_num at he ⊢; exact he)

-- A zero between nonzero entries does not interfere, even after doubling.
example : IsNonadjacentExpansion 1 (9 : ℚ) [1, 0, 8] := by
  have hf₁ : IsFloat 1 (1 : ℚ) := ⟨1, 0, by norm_num, by norm_num⟩
  have hf₀ : IsFloat 1 (0 : ℚ) := ⟨0, 0, by norm_num, by norm_num⟩
  have h₁₀ : Nonoverlapping (1 : ℚ) 0 := Or.inl ⟨1, 0, by norm_num, by norm_num⟩
  have h₁₈ : Nonoverlapping (1 : ℚ) 8 := Or.inr ⟨1, 3, by norm_num, by norm_num⟩
  have h₀₈ : Nonoverlapping (0 : ℚ) 8 := Or.inr ⟨1, 3, by norm_num, by norm_num⟩
  have h₂₀ : Nonoverlapping (2 : ℚ) 0 := Or.inl ⟨1, 1, by norm_num, by norm_num⟩
  have h₂₈ : Nonoverlapping (2 : ℚ) 8 := Or.inr ⟨1, 3, by norm_num, by norm_num⟩
  have h₁₁₆ : Nonoverlapping (1 : ℚ) 16 := Or.inr ⟨1, 4, by norm_num, by norm_num⟩
  have h₀₁₆ : Nonoverlapping (0 : ℚ) 16 := Or.inr ⟨1, 4, by norm_num, by norm_num⟩
  exact ⟨⟨by norm_num, by simp [hf₁, hf₀, isFloat_eight_one], by simp [h₁₀, h₁₈, h₀₈]⟩,
    by norm_num [h₂₀, h₁₀, h₂₈, h₁₁₆, h₀₈, h₀₁₆]⟩

-- An equal nonzero value at two different positions is still tested for overlap.
example : ¬ IsNonoverlappingExpansion 1 (2 : ℚ) [1, 1] := by
  intro h
  exact not_nonoverlapping_self (by norm_num) ((List.pairwise_cons.mp h.2.2).1 1 (by simp))

-- Doubling either component would separate their bits, but the original pair still overlaps.
example : ¬ IsNonadjacentExpansion 1 (2 : ℚ) [1, 1] := by
  intro h
  exact not_nonoverlapping_self (by norm_num) ((List.pairwise_cons.mp h.1.2.2).1 1 (by simp))

-- The empty list has vacuous pair tests, but still needs the correct sum.
example : IsNonadjacentExpansion 0 (0 : ℚ) [] := by
  simp [IsNonadjacentExpansion, IsNonoverlappingExpansion]

example : ¬ IsNonoverlappingExpansion 0 (1 : ℚ) [] := by simp [IsNonoverlappingExpansion]

-- Repeated zeros are permitted, even at precision zero.
example : IsNonadjacentExpansion 0 (0 : ℚ) [0, 0] := by
  have hf : IsFloat 0 (0 : ℚ) := ⟨0, 0, by norm_num, by norm_num⟩
  have hp : Nonoverlapping (0 : ℚ) 0 := Or.inl ⟨0, 0, by norm_num, by norm_num⟩
  simp [IsNonadjacentExpansion, IsNonoverlappingExpansion, hf, hp]

-- At precision zero the significand has to be zero, so even a singleton can fail.
example : ¬ IsNonoverlappingExpansion 0 (1 : ℚ) [1] := by
  intro h
  obtain ⟨m, e, hm, he⟩ := h.2.1 1 (by simp)
  rw [abs_lt] at hm
  norm_num at hm
  have hz : m = 0 := by omega
  norm_num [hz] at he

-- A client keeps the exact sum and can extract the strengthened pair condition.
example {p : ℕ} {x a b : ℚ} (h : IsNonadjacentExpansion p x [a, b]) :
    a + b = x ∧ Nonoverlapping (2 * a) b :=
  ⟨by simpa using h.1.1, ((List.pairwise_cons.mp h.2).1 b (by simp)).1⟩

end Cslib.Algorithms.Lean.FloatingPoint
