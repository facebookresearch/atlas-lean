/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosetRedheffer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# Finite poset Redheffer matrix tests

The numeric checks expand minors and permutation sums without using the Redheffer theorem.
The Boolean diamond also distinguishes all chains through bottom from the nonsingleton ones.
-/

namespace RedPos.Examples

open Finset Matrix IncidenceAlgebra

/-- Index zero is the least element, and the other `n` indices are incomparable leaves. -/
private structure Star (n : ℕ) where
  index : Fin (n + 1)
  deriving DecidableEq, Fintype

private instance {n : ℕ} : PartialOrder (Star n) where
  le x y := x.index = 0 ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h k := h.elim Or.inl (fun e ↦ e ▸ k)
  le_antisymm := by
    rintro ⟨x⟩ ⟨y⟩ (hx | h) (hy | k) <;> simp_all

private instance {n : ℕ} : OrderBot (Star n) where
  bot := ⟨0⟩
  bot_le _ := Or.inl rfl

private instance {n : ℕ} : DecidableLE (Star n) := fun x y ↦
  inferInstanceAs (Decidable (x.index = 0 ∨ x = y))

private instance {n : ℕ} : DecidableLT (Star n) := fun x y ↦
  inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

private instance {n : ℕ} : LocallyFiniteOrder (Star n) := Fintype.toLocallyFiniteOrder

private def starIndex (n : ℕ) : Fin (n + 1) ≃ Star n where
  toFun := Star.mk
  invFun := Star.index
  left_inv _ := rfl
  right_inv _ := rfl

example : ¬ ((⟨1⟩ : Star 2) ≤ ⟨2⟩) ∧ ¬ ((⟨2⟩ : Star 2) ≤ ⟨1⟩) ∧
    ¬ ∃ t : Star 2, ∀ x, x ≤ t := by decide

private theorem fork_matrix : (posetRedheffer (Star 2)).submatrix (starIndex 2) (starIndex 2) =
    !![1, 1, 1; 1, 1, 0; 1, 0, 1] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

example : (posetRedheffer (Star 2)).det = -1 := by
  rw [← det_submatrix_equiv_self (starIndex 2), fork_matrix, det_fin_three]
  decide

example : (posetRedheffer (Star 2)).permanent = 3 := by decide

example : (posetRedheffer (Star 3)).det = -2 := by
  have matrix : (posetRedheffer (Star 3)).submatrix (starIndex 3) (starIndex 3) =
      !![1, 1, 1, 1; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1] := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [← det_submatrix_equiv_self (starIndex 3), matrix, det_succ_row_zero]
  simp_rw [det_fin_three]
  decide

private def diamondIndex : Fin 4 ≃ Bool × Bool where
  toFun := ![(false, false), (false, true), (true, false), (true, true)]
  invFun := fun p ↦ match p with
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  left_inv := by decide
  right_inv := by decide

example : (posetRedheffer (Bool × Bool)).det = 0 := by
  have matrix : (posetRedheffer (Bool × Bool)).submatrix diamondIndex diamondIndex =
      !![1, 1, 1, 1; 1, 1, 0, 1; 1, 0, 1, 1; 1, 0, 0, 1] := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [← det_submatrix_equiv_self diamondIndex, matrix, det_succ_row_zero]
  simp_rw [det_fin_three]
  decide

private theorem diamond_permanent : (posetRedheffer (Bool × Bool)).permanent = 6 := by decide

example : (posetRedheffer (Fin 1)).det = 1 ∧ (posetRedheffer (Fin 1)).permanent = 1 := by
  rw [det_unique, permanent_unique]
  decide

private def BottomChain {P : Type*} [PartialOrder P] [OrderBot P] (s : Finset P) : Prop :=
  ⊥ ∈ s ∧ IsChain (· ≤ ·) (s : Set P)

private instance {P : Type*} [PartialOrder P] [OrderBot P] [DecidableEq P] [DecidableLE P]
    (s : Finset P) : Decidable (BottomChain s) :=
  inferInstanceAs (Decidable (⊥ ∈ s ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ≤ y ∨ y ≤ x))

private def diamondChains := univ.filter (BottomChain (P := Bool × Bool))

example : diamondChains = {{⊥}, {⊥, (false, true)}, {⊥, (true, false)}, {⊥, ⊤},
    {⊥, (false, true), ⊤}, {⊥, (true, false), ⊤}} := by decide

example : diamondChains.card = 6 ∧ (diamondChains.erase {⊥}).card = 5 := by decide

example : (univ.filter (BottomChain (P := Star 2))).card = 3 := by decide

example : (univ.filter (BottomChain (P := Fin 1))).card = 1 := by decide

-- Check both public conclusions on a poset with no greatest element.
example : (posetRedheffer (Star 2)).det = ∑ x : Star 2, mu ℤ (⊥ : Star 2) x ∧
    (posetRedheffer (Star 2)).permanent = (Nat.card {s : Finset (Star 2) // BottomChain s} : ℤ) :=
  Redheffer.det_and_permanent (Star 2)

-- Independently check the Möbius side as well: the two leaves cover bottom.
example : (∑ x : Star 2, mu ℤ (⊥ : Star 2) x) = -1 := by
  have row (x : Star 2) : mu ℤ (⊥ : Star 2) x = if x = ⊥ then 1 else -1 := by
    split_ifs with h
    · simp [h]
    · have interval : Ico (⊥ : Star 2) x = {⊥} := by
        revert h x
        decide
      rw [mu_eq_neg_sum_Ico_of_ne (Ne.symm h), interval, sum_singleton, mu_self]
  simp_rw [row]
  decide

private instance : LocallyFiniteOrder Bool := Fintype.toLocallyFiniteOrder

example : (posetRedheffer (Bool × Bool)).det = ∑ x : Bool × Bool, mu ℤ (⊥ : Bool × Bool) x ∧
    (posetRedheffer (Bool × Bool)).permanent =
      (Nat.card {s : Finset (Bool × Bool) // BottomChain s} : ℤ) :=
  Redheffer.det_and_permanent (Bool × Bool)

example : Nat.card {s : Finset (Bool × Bool) // BottomChain s} = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end RedPos.Examples
