/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EvenFibonacciAccessibility
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.IntervalCases

open MetaMathlibExt

-- The definition also excludes a palette of size zero.
example (r : ℕ) : IsRAccessible r evenFibonacciSet ↔ r = 1 := by
  obtain ⟨hone, hmany⟩ := evenFibonacciSet_degreeOfAccessibility_eq_one
  constructor
  · intro h
    have := ((isRAccessible_iff _ _).mp h).2.1
    by_contra hne
    exact hmany r (by omega) h
  · rintro rfl
    exact hone

-- At the first excluded palette size there is a coloring and a positive forbidden length.
example : ∃ (c : ℕ+ → Fin 2) (k : ℕ), 1 ≤ k ∧ ¬ ∃ x : Fin k → ℕ+,
    IsMonochromatic c x ∧ IsDDiffSequence evenFibonacciSet (fun i => ((x i : ℕ) : ℤ)) := by
  obtain ⟨c, hc⟩ := even_fibonacci_two_coloring_avoids_four_term_diffsequence
  exact ⟨c, 4, by decide, hc⟩

-- Two colors already block arbitrarily long monochromatic even Fibonacci diffsequences.
example : ¬ IsAccessible evenFibonacciSet :=
  fun h => even_fibonacci_not_two_accessible ((isAccessible_iff _).mp h 2 (by decide))

-- Every set of gaps inside the even Fibonacci set, such as the single gap two, inherits the
-- obstruction.
example (D : Set ℕ) (hD : D ⊆ evenFibonacciSet) : ¬ IsRAccessible 2 D := by
  intro hDacc
  obtain ⟨-, -, h⟩ := (isRAccessible_iff _ _).mp hDacc
  apply even_fibonacci_not_two_accessible
  refine (isRAccessible_iff _ _).mpr ⟨?_, by decide, fun c k hk => ?_⟩
  · intro d hd
    obtain ⟨n, rfl⟩ := (mem_evenFibonacciSet_iff d).mp hd
    exact Nat.fib_pos.mpr (by omega)
  · obtain ⟨x, hx, hdiff⟩ := h c k hk
    refine ⟨x, hx, (isDDiffSequence_iff _ _).mpr fun i hi => ?_⟩
    exact ((isDDiffSequence_iff _ _).mp hdiff i hi).imp fun d hd => ⟨hD hd.1, hd.2⟩

-- The obstruction applies at the four-color boundary and to larger palettes.
example : ¬ IsRAccessible 4 positiveFibonacciSet :=
  fibonacciSet_degreeOfAccessibility_le_three.1 4 le_rfl

example : ¬ IsRAccessible 7 positiveFibonacciSet :=
  fibonacciSet_degreeOfAccessibility_le_three.1 7 (by decide)

-- A single coloring works for all four-term progressions of step two, of either parity.
example : ∃ c : ℕ+ → Fin 4, ∀ a : ℕ+, ¬ IsMonochromatic c
    (fun i : Fin 4 => ⟨(a : ℕ) + 2 * (i : ℕ), Nat.add_pos_left a.pos _⟩) := by
  obtain ⟨c, hc⟩ := fibonacciSet_degreeOfAccessibility_le_three.2
  refine ⟨c, fun a hmono => hc ⟨_, hmono, (isDDiffSequence_iff _ _).mpr ?_⟩⟩
  intro i hi
  refine ⟨2, (mem_positiveFibonacciSet_iff 2).mpr ⟨3, by decide, by decide⟩, ?_⟩
  simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

private def fourEvenFibTerms : Fin 4 → ℕ+ := ![1, 3, 11, 45]

private theorem fourEvenFibTerms_isDDiffSequence :
    IsDDiffSequence evenFibonacciSet (fun i => ((fourEvenFibTerms i : ℕ) : ℤ)) := by
  apply (isDDiffSequence_iff _ _).mpr
  intro i hi
  have hi' : i < 3 := by omega
  interval_cases i
  · refine ⟨2, (mem_evenFibonacciSet_iff 2).mpr ⟨0, by decide⟩, ?_⟩
    exact (by decide : ((fourEvenFibTerms 1 : ℕ) : ℤ) - (fourEvenFibTerms 0 : ℕ) = 2)
  · refine ⟨8, (mem_evenFibonacciSet_iff 8).mpr ⟨1, by decide⟩, ?_⟩
    exact (by decide : ((fourEvenFibTerms 2 : ℕ) : ℤ) - (fourEvenFibTerms 1 : ℕ) = 8)
  · refine ⟨34, (mem_evenFibonacciSet_iff 34).mpr ⟨2, by decide⟩, ?_⟩
    exact (by decide : ((fourEvenFibTerms 3 : ℕ) : ℤ) - (fourEvenFibTerms 2 : ℕ) = 34)

-- Gaps 2, 8 and 34 give a four-term diffsequence; the scaled floors at 1 and 11
-- are 0 and 3 respectively, so it is not monochromatic in the floor-parity coloring.
example : IsDDiffSequence evenFibonacciSet (fun i => ((fourEvenFibTerms i : ℕ) : ℤ)) ∧
    ¬ IsMonochromatic (fun n : ℕ+ =>
      if ⌊-Real.goldenConj * (n : ℕ) / 2⌋ % 2 = 0 then (0 : Fin 2) else 1) fourEvenFibTerms := by
  refine ⟨fourEvenFibTerms_isDDiffSequence, fun h => ?_⟩
  have hlo : (11 / 5 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : √5 < (23 / 10 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₁ : ⌊-Real.goldenConj * 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr (by
    simp only [Real.goldenConj, Int.cast_zero, mul_one, zero_add]
    constructor <;> linarith only [hlo, hhi])
  have h₁₁ : ⌊-Real.goldenConj * 11 / 2⌋ = 3 := Int.floor_eq_iff.mpr (by
    norm_num only [Real.goldenConj, Int.cast_ofNat]
    constructor <;> linarith only [hlo, hhi])
  have heq := h.color_eq 0 2
  have hfirst : (fourEvenFibTerms 0 : ℕ) = 1 := by decide
  have hthird : (fourEvenFibTerms 2 : ℕ) = 11 := by decide
  simp only [hfirst, hthird, Nat.cast_one, Nat.cast_ofNat, h₁, h₁₁] at heq
  exact (by decide : (0 : Fin 2) ≠ 1) heq

example : ∃ c : ℕ+ → Fin 2, ¬ IsMonochromatic c fourEvenFibTerms := by
  obtain ⟨c, hc⟩ := even_fibonacci_two_coloring_avoids_four_term_diffsequence
  exact ⟨c, fun h => hc ⟨fourEvenFibTerms, h, fourEvenFibTerms_isDDiffSequence⟩⟩
