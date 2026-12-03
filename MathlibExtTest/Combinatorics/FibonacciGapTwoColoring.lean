/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FibonacciGapTwoColoring
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith

/-! # Tests for Fibonacci-gap colorings -/

namespace MetaMathlibExt

private def threeGapAP (a : ℕ+) (i : Fin 6) : ℕ+ :=
  ⟨(a : ℕ) + (i : ℕ) * 3, by have := a.pos; omega⟩

private lemma threeGapAP_isDAP (a : ℕ+) : IsDAP positiveFibonacciSet 6 (threeGapAP a) := by
  refine (isDAP_iff _ _ _).mpr ⟨a, 3, ?_, fun _ => rfl⟩
  exact (mem_positiveFibonacciSet_iff 3).mpr ⟨4, by decide, by decide⟩

-- In the six-term progression starting at 1 with gap 3, the scaled fractional parts
-- at the second and third terms (4 and 7) lie in different halves of the unit interval.
example : IsDAP positiveFibonacciSet 6 (threeGapAP 1) ∧
    Int.fract (((2 + Real.goldenConj) / 5) * (threeGapAP 1 1 : ℕ)) < 1 / 2 ∧
    1 / 2 ≤ Int.fract (((2 + Real.goldenConj) / 5) * (threeGapAP 1 2 : ℕ)) := by
  refine ⟨threeGapAP_isDAP 1, ?_⟩
  let α : ℝ := (2 + Real.goldenConj) / 5
  change Int.fract (α * 4) < 1 / 2 ∧ 1 / 2 ≤ Int.fract (α * 7)
  have hs₁ : (11 / 5 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs₂ : √5 < (23 / 10 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα₁ : (27 / 100 : ℝ) < α := by
    dsimp [α, Real.goldenConj]
    linarith only [hs₂]
  have hα₂ : α < 28 / 100 := by
    dsimp [α, Real.goldenConj]
    linarith only [hs₁]
  have h₄ : ⌊α * 4⌋ = 1 := Int.floor_eq_iff.mpr (by
    simp only [Int.cast_one]
    constructor <;> linarith only [hα₁, hα₂])
  have h₇ : ⌊α * 7⌋ = 1 := Int.floor_eq_iff.mpr (by
    simp only [Int.cast_one]
    constructor <;> linarith only [hα₁, hα₂])
  simp only [Int.fract, h₄, h₇, Int.cast_one]
  constructor <;> linarith only [hα₁, hα₂]

-- Client example: one coloring rules out all six-term progressions of gap 3.
example : ∃ c : ℕ+ → Fin 2, ∀ a : ℕ+, ¬ IsMonochromatic c (threeGapAP a) := by
  obtain ⟨c, hc⟩ := fibonacci_two_coloring_avoids_six_term_AP
  exact ⟨c, fun a h => hc ⟨threeGapAP a, h, threeGapAP_isDAP a⟩⟩

-- The same concrete progression also rules out this simpler coloring at length six:
-- its first and last terms are 1 and 16, of opposite parities.
example : IsDAP positiveFibonacciSet 6 (threeGapAP 1) ∧
    ¬ IsMonochromatic (fun n : ℕ+ => (⟨(n : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      (threeGapAP 1) := by
  refine ⟨threeGapAP_isDAP 1, fun h => ?_⟩
  exact (by decide : (1 : Fin 2) ≠ 0) (h.color_eq 0 5)

-- Client example: 2-largeness of the positive Fibonacci set leads to a contradiction.
example (h : IsRLarge 2 positiveFibonacciSet) : False := fibonacci_not_two_large h

-- At the rounding tie α = 1/2 and d = 1, parity separates every pair with that gap.
private def parityColor (v : ℕ+) : Fin 2 := ⟨(v : ℕ) % 2, Nat.mod_lt _ two_pos⟩

example : ¬ ∃ x : Fin 2 → ℕ+, IsMonochromatic parityColor x ∧ IsDAP {1} 2 x := by
  rintro ⟨x, hm, ha⟩
  obtain ⟨a, d, hd, hx⟩ := (isDAP_iff _ _ _).mp ha
  have hd' : d = 1 := hd
  have hparity := congrArg Fin.val (hm.color_eq 0 1)
  change (x 0 : ℕ) % 2 = (x 1 : ℕ) % 2 at hparity
  rw [hx 0, hx 1, hd'] at hparity
  simp at hparity
  omega

-- The nearest-integer distance is exactly one half and the ceiling gives two terms.
example : ∃ c : ℕ+ → Fin 2,
    ¬ ∃ x : Fin 2 → ℕ+, IsMonochromatic c x ∧ IsDAP {1} 2 x := by
  have hsep : ∀ d ∈ ({1} : Set ℕ), (1 / 2 : ℝ) ≤
      |(1 / 2 : ℝ) * (d : ℝ) - round ((1 / 2 : ℝ) * (d : ℝ))| := by
    intro d hd
    have hd' : d = 1 := hd
    subst d
    norm_num [round_eq]
  have hceil : Nat.ceil ((2 * (1 / 2 : ℝ))⁻¹) = 1 := by norm_num
  have h := two_coloring_avoids_long_DAP {1} (by simp) (1 / 2) (1 / 2)
    (by norm_num) hsep
  rwa [hceil] at h

-- Progressions for the five-term regularity theorem.
private def fiveTermAP (d : ℕ) (i : Fin 5) : ℕ+ :=
  ⟨1 + i.val * d, by omega⟩

private lemma fiveTermAP_isDAP {d : ℕ} (hd : d ∈ positiveFibonacciSet) :
    IsDAP positiveFibonacciSet 5 (fiveTermAP d) :=
  (isDAP_iff _ _ _).mpr ⟨1, d, hd, fun _ => rfl⟩

-- Independently compute the nearest integers for gaps 2, 3, and 233 at the scale used in
-- the five-term proof. Gap 3 is on the nearer side of the separation threshold.
example :
    let α : ℝ := (2 + Real.goldenConj) / 5
    (1 / 8 : ℝ) ≤ |α * 2 - round (α * 2)| ∧
    (1 / 8 : ℝ) ≤ |α * 3 - round (α * 3)| ∧
    (1 / 8 : ℝ) ≤ |α * 233 - round (α * 233)| := by
  let α : ℝ := (2 + Real.goldenConj) / 5
  have hlo : (2.236 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : √5 < (2.2361 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα₁ : (0.27639 : ℝ) < α := by
    dsimp [α, Real.goldenConj]
    linarith only [hhi]
  have hα₂ : α < 0.2764 := by
    dsimp [α, Real.goldenConj]
    linarith only [hlo]
  have h2 : round (α * 2) = 1 := round_eq_iff.mpr (by
    constructor <;> norm_num <;> linarith only [hα₁, hα₂])
  have h3 : round (α * 3) = 1 := round_eq_iff.mpr (by
    constructor <;> norm_num <;> linarith only [hα₁, hα₂])
  have h233 : round (α * 233) = 64 := round_eq_iff.mpr (by
    constructor <;> norm_num <;> linarith only [hα₁, hα₂])
  dsimp only
  change (1 / 8 : ℝ) ≤ |α * 2 - round (α * 2)| ∧
    (1 / 8 : ℝ) ≤ |α * 3 - round (α * 3)| ∧ (1 / 8 : ℝ) ≤ |α * 233 - round (α * 233)|
  rw [h2, h3, h233]
  norm_num only [Int.cast_one, Int.cast_ofNat]
  exact ⟨(by linarith only [hα₂, neg_le_abs (α * 2 - 1)]),
    (by linarith only [hα₂, neg_le_abs (α * 3 - 1)]),
    (by linarith only [hα₁, le_abs_self (α * 233 - 64)])⟩

-- The length-five gap-one progression independently witnesses the one-color case.
example (c : ℕ+ → Fin 1) :
    IsMonochromatic c (fiveTermAP 1) ∧ IsDAP positiveFibonacciSet 5 (fiveTermAP 1) := by
  exact ⟨IsMonochromatic.of_color_eq (fun _ => Subsingleton.elim _ (0 : Fin 1)),
    fiveTermAP_isDAP ((mem_positiveFibonacciSet_iff 1).mpr ⟨2, by decide, by decide⟩)⟩

-- Client: the two-color witness splits five terms with Fibonacci gap 233.
example : ∃ c : ℕ+ → Fin 2, ¬ IsMonochromatic c (fiveTermAP 233) := by
  obtain ⟨c, hc⟩ := fibonacci_gap_progressions_not_two_regular.1
  exact ⟨c, fun h => hc ⟨_, h,
    fiveTermAP_isDAP ((mem_positiveFibonacciSet_iff 233).mpr ⟨13, by decide, by decide⟩)⟩⟩

end MetaMathlibExt
