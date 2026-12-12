/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShortestSeparatingTuplesInTheBerlekampAlgebra

import Mathlib.FieldTheory.Finite.Extension
import Mathlib

open Polynomial Finset

example :
    let factors : Fin 5 → (ZMod 2)[X] :=
      ![X + 1, X ^ 2 + X + 1, X ^ 4 + X + 1, X ^ 4 + X ^ 3 + 1, X ^ 4 + X ^ 3 + X ^ 2 + X + 1]
    ((∏ i, factors i) = (X ^ 15 - 1 : (ZMod 2)[X])) ∧
    (let B := {x : AdjoinRoot (∏ i, factors i) // x ^ Fintype.card (ZMod 2) = x}
    ∃ d : B ≃ (Fin 5 → ZMod 2),
      Nat.card {w : Fin 3 → B // ∀ i j, (∀ l, d (w l) i = d (w l) j) ↔ i = j} = 6720 ∧
        ¬∃ w : Fin 2 → B, Function.Injective (fun i l ↦ d (w l) i)) := by
  intro factors
  have twoZero : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [Polynomial.C_ofNat, map_zero] using
      congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (by decide : (2 : ZMod 2) = 0)
  have degrees (i : Fin 5) : (factors i).natDegree = ![1, 2, 4, 4, 4] i := by
    fin_cases i <;> dsimp [factors] <;> compute_degree <;> decide
  have monicF (i : Fin 5) : (factors i).Monic := by
    fin_cases i <;> dsimp [factors] <;> monicity <;> decide
  have irrF (i : Fin 5) : Irreducible (factors i) := by
    fin_cases i
    · apply Polynomial.irreducible_of_degree_eq_one
      dsimp [factors]; compute_degree; decide
    · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · rw [degrees]; decide
      · intro x; change (X ^ 2 + X + 1 : (ZMod 2)[X]).eval x ≠ 0
        simp only [eval_X, eval_pow, eval_add, eval_one]
        exact (by decide +kernel : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0) x
    · change Irreducible (factors 2)
      have h : (factors 2).natDegree = 4 := degrees 2
      apply (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [h]; decide)).mpr
      rw [h, Nat.card_zmod]
      constructor
      · use X ^ 12 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X
        change X ^ 16 - X = (X ^ 4 + X + 1) * _
        linear_combination ((-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + (-1) * X ^ 4 + (-1) * X
          ^ 6 + (-1) * X ^ 8 + (-1) * X ^ 9 + (-1) * X ^ 12 + (-1) * X ^ 5 + (-1) * X ^ 7 + (-1)
          * X ^ 10 + (-1) * X ^ 13) * twoZero
      · intro m D H
        have L : m = 1 ∨ m = 2 := by
          let j : Fin 5 := ⟨m, by have := Nat.le_of_dvd (by decide : 0 < 4) D; omega⟩
          exact (by decide : ∀ j : Fin 5, j.val ∣ 4 → j.val ≠ 4 → j.val = 1 ∨ j.val = 2) j D H
        rcases L with rfl | rfl
        · use 1, X ^ 2 + X + 1
          change _ * (X ^ 4 + X + 1) + _ * (X ^ 2 - X) = 1
          linear_combination ((1) * X ^ 4) * twoZero
        · use 1, 1
          change _ * (X ^ 4 + X + 1) + _ * (X ^ 4 - X) = 1
          linear_combination ((1) * X ^ 4) * twoZero
    · change Irreducible (factors 3)
      have h : (factors 3).natDegree = 4 := degrees 3
      apply (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [h]; decide)).mpr
      rw [h, Nat.card_zmod]
      constructor
      · use X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X
        change X ^ 16 - X = (X ^ 4 + X ^ 3 + 1) * _
        linear_combination ((-1) * X ^ 1 + (-1) * X ^ 4 + (-1) * X ^ 5 + (-1) * X ^ 7 + (-1) * X
          ^ 9 + (-1) * X ^ 10 + (-1) * X ^ 11 + (-1) * X ^ 12 + (-1) * X ^ 8 + (-1) * X ^ 13 +
          (-1) * X ^ 14 + (-1) * X ^ 15) * twoZero
      · intro m D H
        have L : m = 1 ∨ m = 2 := by
          let j : Fin 5 := ⟨m, by have := Nat.le_of_dvd (by decide : 0 < 4) D; omega⟩
          exact (by decide : ∀ j : Fin 5, j.val ∣ 4 → j.val ≠ 4 → j.val = 1 ∨ j.val = 2) j D H
        rcases L with rfl | rfl
        · use 1, X ^ 2
          change _ * (X ^ 4 + X ^ 3 + 1) + _ * (X ^ 2 - X) = 1
          linear_combination ((1) * X ^ 4) * twoZero
        · use X ^ 3 + X ^ 2 + 1, X ^ 3 + X
          change _ * (X ^ 4 + X ^ 3 + 1) + _ * (X ^ 4 - X) = 1
          linear_combination ((1) * X ^ 3 + (1) * X ^ 5 + (1) * X ^ 6 + (1) * X ^ 7) * twoZero
    · change Irreducible (factors 4)
      have h : (factors 4).natDegree = 4 := degrees 4
      apply (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [h]; decide)).mpr
      rw [h, Nat.card_zmod]
      constructor
      · use X ^ 12 + X ^ 11 + X ^ 7 + X ^ 6 + X ^ 2 + X
        change X ^ 16 - X = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * _
        linear_combination ((-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 6 + (-1) * X ^ 7 + (-1) * X
          ^ 11 + (-1) * X ^ 12 + (-1) * X ^ 3 + (-1) * X ^ 8 + (-1) * X ^ 13 + (-1) * X ^ 4 +
          (-1) * X ^ 9 + (-1) * X ^ 14 + (-1) * X ^ 5 + (-1) * X ^ 10 + (-1) * X ^ 15) * twoZero
      · intro m D H
        have L : m = 1 ∨ m = 2 := by
          let j : Fin 5 := ⟨m, by have := Nat.le_of_dvd (by decide : 0 < 4) D; omega⟩
          exact (by decide : ∀ j : Fin 5, j.val ∣ 4 → j.val ≠ 4 → j.val = 1 ∨ j.val = 2) j D H
        rcases L with rfl | rfl
        · use 1, X ^ 2 + 1
          change _ * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) + _ * (X ^ 2 - X) = 1
          linear_combination ((1) * X ^ 2 + (1) * X ^ 4) * twoZero
        · use X ^ 3 + X + 1, X ^ 3 + X ^ 2
          change _ * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) + _ * (X ^ 4 - X) = 1
          linear_combination ((1) * X ^ 1 + (1) * X ^ 2 + (1) * X ^ 3 + (1) * X ^ 4 + (1) * X ^ 5
            + (1) * X ^ 6 + (1) * X ^ 7) * twoZero
  have different : Function.Injective factors := by
    intro i j H; have W := congrArg (fun f : (ZMod 2)[X] => ![f.coeff 0, f.coeff 1, f.coeff 2,
      f.coeff 3, f.coeff 4]) H
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [factors,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] at W)
  constructor
  · simp [Fin.prod_univ_succ, factors]
    linear_combination ((1) * 1 + (2) * X ^ 1 + (4) * X ^ 2 + (6) * X ^ 3 + (9) * X ^ 4 + (13) *
      X ^ 5 + (16) * X ^ 6 + (17) * X ^ 7 + (17) * X ^ 8 + (16) * X ^ 9 + (13) * X ^ 10 + (9) * X
      ^ 11 + (6) * X ^ 12 + (4) * X ^ 13 + (2) * X ^ 14) * twoZero
  · intro B
    obtain ⟨d, _, N, M⟩ := MetaMathlibExt.shortest_separating_lists_in_the_berlekamp_algebra
      (ZMod 2) 5 factors monicF irrF different
    exact ⟨d, (N 3 5 id Function.surjective_id).trans (by decide +kernel),
      fun h ↦ (by decide : ¬5 ≤ Fintype.card (ZMod 2) ^ 2) ((M 2).mp h)⟩

example :
    let f : Fin 5 → (ZMod 2)[X] := ![X + 1, X ^ 2 + X + 1, X ^ 4 + X + 1, X ^ 4 + X ^ 3 + 1, X ^
      4 + X ^ 3 + X ^ 2 + X + 1]
    let a : Fin 3 → (ZMod 2)[X] := ![X ^ 12 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X
      ^ 3 + X ^ 2 + X, X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 2 + X, X ^ 14 + X
      ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X]
    ∀ (j : Fin 3) (i : Fin 5), f i ∣ a j - C ((i.val / 2 ^ j.val % 2 : ℕ) : ZMod 2) := by
  intro f a j i
  have c : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  fin_cases j <;> fin_cases i
  · use X ^ 11 + X ^ 10 + X ^ 8 + X ^ 5 + X ^ 3 + X
    change (X ^ 12 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) - C (0
      : ZMod 2) = (X + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 11) * c
  · use X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 3 + 1
    change (X ^ 12 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) - C (1
      : ZMod 2) = (X ^ 2 + X + 1) * _
    rw [map_one]
    linear_combination ((-1) * X ^ 8 + (-1) * X ^ 9 + (-1) * X ^ 10 + (-1) * 1 + (-1) * X ^ 7 +
      (-1) * X ^ 11) * c
  · use X ^ 8 + X ^ 6 + X ^ 3 + X
    change (X ^ 12 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) - C (0
      : ZMod 2) = (X ^ 4 + X + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 7) * c
  · use X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1
    change (X ^ 12 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) - C (1
      : ZMod 2) = (X ^ 4 + X ^ 3 + 1) * _
    rw [map_one]
    linear_combination ((-1) * X ^ 4 + (-1) * X ^ 5 + (-1) * X ^ 8 + (-1) * 1 + (-1) * X ^ 7 +
      (-1) * X ^ 11) * c
  · use X ^ 8 + X ^ 7 + X ^ 6 + X
    change (X ^ 12 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) - C (0
      : ZMod 2) = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 8 + (-1) * X ^ 9 + (-1) * X ^ 10 + (-1) * X ^ 7 + (-1) * X ^
      11) * c
  · use X ^ 13 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X
    change (X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 2 + X) - C (0 : ZMod 2) = (X
      + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 5 + (-1) * X ^ 6 + (-1) * X ^ 9 + (-1) * X ^ 10) * c
  · use X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 3 + X
    change (X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 2 + X) - C (0 : ZMod 2) = (X
      ^ 2 + X + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 7 + (-1) * X ^ 8 + (-1) * X ^ 3 + (-1) * X ^ 5 + (-1) * X ^ 6
      + (-1) * X ^ 10 + (-1) * X ^ 12 + (-1) * X ^ 9) * c
  · use X ^ 10 + X ^ 9 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
    change (X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 2 + X) - C (1 : ZMod 2) = (X
      ^ 4 + X + 1) * _
    rw [map_one]
    linear_combination ((-1) * X ^ 4 + (-1) * 1 + (-1) * X ^ 3 + (-1) * X ^ 5 + (-1) * X ^ 9 +
      (-1) * X ^ 10 + (-1) * X ^ 6) * c
  · use X ^ 10 + X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1
    change (X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 2 + X) - C (1 : ZMod 2) = (X
      ^ 4 + X ^ 3 + 1) * _
    rw [map_one]
    linear_combination ((-1) * X ^ 4 + (-1) * X ^ 7 + (-1) * 1 + (-1) * X ^ 3 + (-1) * X ^ 10 +
      (-1) * X ^ 5 + (-1) * X ^ 6) * c
  · use X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X
    change (X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 2 + X) - C (0 : ZMod 2) = (X
      ^ 4 + X ^ 3 + X ^ 2 + X + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 4 + (-2) * X ^ 7 + (-2) * X ^ 8 + (-1) * X ^ 11 + (-1) * X ^
      3 + (-2) * X ^ 5 + (-2) * X ^ 6 + (-2) * X ^ 10 + (-2) * X ^ 9 + (-1) * X ^ 12) * c
  · use X ^ 13 + X ^ 11 + X ^ 8 + X ^ 6 + X ^ 3 + X
    change (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 +
      X ^ 2 + X) - C (0 : ZMod 2) = (X + 1) * _
    rw [map_zero]
    ring
  · use X ^ 12 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X
    change (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 +
      X ^ 2 + X) - C (0 : ZMod 2) = (X ^ 2 + X + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + (-1) * X ^ 9 + (-1) * X ^ 5
      + (-1) * X ^ 10) * c
  · use X ^ 10 + X ^ 9 + X ^ 8 + X ^ 5 + X ^ 3 + X
    change (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 +
      X ^ 2 + X) - C (0 : ZMod 2) = (X ^ 4 + X + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 9 + (-1) * X ^ 5 + (-1) * X ^ 10) * c
  · use X ^ 10 + X ^ 8 + X ^ 6 + X ^ 3 + X ^ 2 + X
    change (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 +
      X ^ 2 + X) - C (0 : ZMod 2) = (X ^ 4 + X ^ 3 + 1) * _
    rw [map_zero]
    linear_combination ((-1) * X ^ 6 + (-1) * X ^ 10 + (-1) * X ^ 5) * c
  · use X ^ 10 + X ^ 6 + 1
    change (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 +
      X ^ 2 + X) - C (1 : ZMod 2) = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * _
    rw [map_one]
    linear_combination ((-1) * 1 + (-1) * X ^ 10) * c

example :
    let patterns := (List.finRange 1024).map fun v =>
      ((List.finRange 5).map fun i => v.val / 4 ^ i.val % 4).eraseDups.length
    (patterns.count 1, patterns.count 2, patterns.count 3, patterns.count 4) =
      (4, 180, 600, 240) := by decide +kernel
