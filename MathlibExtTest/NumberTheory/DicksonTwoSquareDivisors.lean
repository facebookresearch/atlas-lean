/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DicksonTwoSquareDivisors

-- x^2 + 2y^2 = 1 has the solutions (±1, 0); the only divisor 1 is congruent to 1 mod 8.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = ((1 : ℕ) : ℤ)} : ℤ) = 2 := by
  rw [MetaMathlibExt.card_sq_add_two_mul_sq_eq 1 (by norm_num)]
  decide +kernel

-- x^2 + 2y^2 = 5 has no solutions: the divisors 1 and 5 cancel modulo 8.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = ((5 : ℕ) : ℤ)} : ℤ) = 0 := by
  rw [MetaMathlibExt.card_sq_add_two_mul_sq_eq 5 (by norm_num)]
  decide +kernel

-- x^2 + 2y^2 = 3 has the four solutions (±1, ±1).
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = ((3 : ℕ) : ℤ)} : ℤ) = 4 := by
  rw [MetaMathlibExt.card_sq_add_two_mul_sq_eq 3 (by norm_num)]
  decide +kernel

open Finset MetaMathlibExt

-- Count in a box directly, independently of the divisor formulas.
private lemma card_small_ellipse (n : ℕ) (hn : n ≤ 8) :
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (n : ℤ)} =
      (((Icc (-2 : ℤ) 2) ×ˢ (Icc (-2 : ℤ) 2)).filter
        (fun p => p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (n : ℤ))).card := by
  apply Nat.subtype_card
  intro p
  simp only [mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro hp
  have hn' : (n : ℤ) ≤ 8 := by exact_mod_cast hn
  have hb (z : ℤ) (hz : z ^ 2 ≤ 8) : -2 ≤ z ∧ z ≤ 2 := by
    constructor
    · by_contra! h
      have hz' : 3 ≤ -z := by omega
      nlinarith only [hz, pow_le_pow_left₀ (by decide : 0 ≤ (3 : ℤ)) hz' 2]
    · by_contra! h
      have hz' : 3 ≤ z := by omega
      nlinarith only [hz, pow_le_pow_left₀ (by decide : 0 ≤ (3 : ℤ)) hz' 2]
  exact ⟨hb _ (by nlinarith only [hp, hn', sq_nonneg p.2]),
    hb _ (by nlinarith only [hp, hn', sq_nonneg p.1, sq_nonneg p.2])⟩

example : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 0} = 1 := by
  change Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(0 : ℕ) : ℤ)} = _
  rw [card_small_ellipse 0 (by decide)]
  decide +kernel

example : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 1} = 3 := by
  change Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(1 : ℕ) : ℤ)} = _
  rw [card_small_ellipse 1 (by decide)]
  decide +kernel

example : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 2} = 5 := by
  change Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(2 : ℕ) : ℤ)} = _
  rw [card_small_ellipse 2 (by decide)]
  decide +kernel

example : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 5} = 11 := by
  change Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(5 : ℕ) : ℤ)} = _
  rw [card_small_ellipse 5 (by decide)]
  decide +kernel

-- At n = 8, the two lists of shifted quotients are (2, 1) and (2, 1), so each
-- residue count is one, and there are 17 lattice points in the ellipse.
example :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 8} : ℤ) =
      1 + 2 * shiftedFloorResidueCount 2 (3 / 4) 0 1 2 +
        2 * shiftedFloorResidueCount 2 (1 / 4) 0 1 2 + 2 * 8 + 2 * 2 - 4 * 2 := by
  have h₃ : shiftedFloorResidueCount 2 (3 / 4) 0 1 2 = 1 := by
    have h :=
      shiftedFloorResidueCount_eq_card_filter_nat_div 2 8 3 4 (by decide) 0 (by norm_num) 1 2
    have hc : ((Icc 1 2).filter
        (fun k => (((8 + 3 * k) / (4 * k) : ℕ) : ℤ) ≡ 1 [ZMOD 2])).card = 1 := by
      decide +kernel
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans hc
  have h₁ : shiftedFloorResidueCount 2 (1 / 4) 0 1 2 = 1 := by
    have h :=
      shiftedFloorResidueCount_eq_card_filter_nat_div 2 8 1 4 (by decide) 0 (by norm_num) 1 2
    have hc : ((Icc 1 2).filter
        (fun k => (((8 + 1 * k) / (4 * k) : ℕ) : ℤ) ≡ 1 [ZMOD 2])).card = 1 := by
      decide +kernel
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h
    exact h.trans hc
  change (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(8 : ℕ) : ℤ)} : ℤ) = _
  rw [card_small_ellipse 8 (by decide), h₃, h₁]
  decide +kernel

-- The completed theorem supplies the general shifted-residue identity at radius squared 8.
example :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 8} : ℤ) =
      1 + 2 * shiftedFloorResidueCount 2 (3 / 4) 0 1 2 +
        2 * shiftedFloorResidueCount 2 (1 / 4) 0 1 2 + 2 * 8 + 2 * 2 - 4 * 2 := by
  have h := card_sq_add_two_mul_sq_ellipse_eq.2.2.2.2 8 (by decide) (by decide) (by decide)
  norm_num [Int.fract] at h ⊢
  simpa using h

-- At n = 6, the offset is 1/2. The two quotient lists are (2, 1) and (1, 1),
-- and the ellipse has five points at each of y = -1, 0, and 1.
example :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 6} : ℤ) =
      1 + 2 * shiftedFloorResidueCount 2 (3 / 4) (Int.fract (-(6 : ℝ) / 4)) 1 2 +
        2 * shiftedFloorResidueCount 2 (1 / 4) (Int.fract (-(6 : ℝ) / 4)) 1 2 +
        2 * 6 + 2 * 2 - 4 * 2 := by
  have hθ : Int.fract (-(6 : ℝ) / 4) = 1 / 2 := by norm_num [Int.fract]
  have hquot (a : ℕ) :
      shiftedFloorResidueCount 2 (a / (4 : ℝ)) (1 / 2) 1 2 =
        ((Icc 1 2).filter (fun k => (((6 + a * k) / (4 * k) : ℕ) : ℤ) ≡ 1 [ZMOD 2])).card := by
    simpa only [Nat.cast_ofNat] using
      shiftedFloorResidueCount_eq_card_filter_nat_div 2 6 a 4 (by decide) (1 / 2) (by norm_num) 1 2
  have h₃ : shiftedFloorResidueCount 2 (3 / 4) (1 / 2) 1 2 = 1 := by
    simpa only [Nat.cast_ofNat] using (hquot 3).trans (by decide +kernel)
  have h₁ : shiftedFloorResidueCount 2 (1 / 4) (1 / 2) 1 2 = 2 := by
    simpa only [Nat.cast_one] using (hquot 1).trans (by decide +kernel)
  have hcard : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(6 : ℕ) : ℤ)} = 15 := by
    rw [card_small_ellipse 6 (by decide)]
    decide +kernel
  change (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(6 : ℕ) : ℤ)} : ℤ) = _
  rw [hcard, hθ, h₃, h₁]
  norm_num

-- Specializing the public theorem checks that it retains this nonzero offset.
example :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 6} : ℤ) =
      1 + 2 * shiftedFloorResidueCount 2 (3 / 4) (1 / 2) 1 2 +
        2 * shiftedFloorResidueCount 2 (1 / 4) (1 / 2) 1 2 + 2 * 6 + 2 * 2 - 4 * 2 := by
  have h := card_sq_add_two_mul_sq_ellipse_eq.2.2.2.2 6 (by decide) (by decide) (by decide)
  have hN : ⌈(3 / 2 : ℝ)⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  norm_num [Int.fract] at h ⊢
  norm_num [hN] at h
  exact h

-- Dent and Shor, Example 50: at radius squared 29 the cutoff is 8 and the offset is 3/4.
-- The two lists have, respectively, four and six odd entries.
example : shiftedFloorResidueCount 8 (3 / 4) (3 / 4) 1 2 = 4 ∧
    shiftedFloorResidueCount 8 (1 / 4) (3 / 4) 1 2 = 6 := by
  have hquot (a : ℕ) :
      shiftedFloorResidueCount 8 (a / (4 : ℝ)) (3 / 4) 1 2 =
        ((Icc 1 8).filter (fun k => (((29 + a * k) / (4 * k) : ℕ) : ℤ) ≡ 1 [ZMOD 2])).card := by
    simpa only [Nat.cast_ofNat] using
      shiftedFloorResidueCount_eq_card_filter_nat_div 8 29 a 4 (by decide) (3 / 4) (by norm_num) 1 2
  constructor
  · simpa only [Nat.cast_ofNat] using (hquot 3).trans (by decide +kernel)
  · simpa only [Nat.cast_one] using (hquot 1).trans (by decide +kernel)
