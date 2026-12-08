/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA264025.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic

@[expose] public section

open OpenConjectures.NumberTheory.OeisA264025

theorem OpenConjecturesTest.NumberTheory.OeisA264025.Meaning.boundaryCheck1 :
  squareHexagonalTriangularPrimeRepresentationCount 0 = 0 := by
  unfold squareHexagonalTriangularPrimeRepresentationCount
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨?_⟩
  rintro ⟨⟨x, y, z⟩, h, hp⟩
  have hz : z = 0 := by
    by_contra hn
    have hge : 1 ≤ z := by omega
    have hd : 1 ≤ z * (z + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr (by nlinarith)
    omega
  subst z
  norm_num at hp

theorem OpenConjecturesTest.NumberTheory.OeisA264025.Meaning.boundaryCheck2 :
  squareHexagonalTriangularPrimeRepresentationCount 1 = 1 := by
  unfold squareHexagonalTriangularPrimeRepresentationCount
  apply Nat.card_eq_one_iff_exists.mpr
  let point : {p : ℕ × ℕ × ℕ //
      let (x, y, z) := p
      x ^ 2 + y * (2 * y + 1) + z * (z + 1) / 2 = 1 ∧
        (Nat.Prime z ∨ Nat.Prime (z + 1))} := ⟨(0, 0, 1), by norm_num⟩
  refine ⟨point, ?_⟩
  rintro ⟨⟨x, y, z⟩, h, hp⟩
  apply Subtype.ext
  have hz0 : z ≠ 0 := by intro hz; subst z; norm_num at hp
  have hz : z = 1 := by
    have hle : z ≤ 1 := by
      by_contra hn
      have hge : 2 ≤ z := by omega
      have hd : 3 ≤ z * (z + 1) / 2 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr (by nlinarith)
      omega
    omega
  subst z
  norm_num at h
  have hx : x = 0 := by nlinarith
  have hy : y = 0 := by nlinarith
  simp [point, hx, hy]

-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA264025.Meaning.nonunitCount3 :
    squareHexagonalTriangularPrimeRepresentationCount 3 = 1 := by
  unfold squareHexagonalTriangularPrimeRepresentationCount
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨(0, 0, 2), by norm_num⟩, ?_⟩
  rintro ⟨⟨x, y, z⟩, h, hp⟩
  apply Subtype.ext
  have hxsq : x ^ 2 ≤ 3 := by omega
  have hyterm : y * (2 * y + 1) ≤ 3 := by omega
  have hx : x ≤ 1 := by
    by_contra hn
    have hge : 2 ≤ x := by omega
    have hsq : 4 ≤ x ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hge hge
    omega
  have hy : y ≤ 1 := by
    by_contra hn
    have hge : 2 ≤ y := by omega
    have hfactor : 5 ≤ 2 * y + 1 := by omega
    have hmul : 2 * 5 ≤ y * (2 * y + 1) := Nat.mul_le_mul hge hfactor
    omega
  have ht : z * (z + 1) / 2 < 4 := by omega
  have hzprod : z * (z + 1) < 4 * 2 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp ht
  have hz : z ≤ 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> interval_cases z
  all_goals norm_num at h
  all_goals norm_num at hp
  rfl
