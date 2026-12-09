/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableRepetendColumnsNeOfCardLeThree

/-!
# Tests for distinct columns in small repetend tables

The theorem gives injective column maps for one-row, three-row, and two-row tables, including
periods three, four, and six and both odd and even moduli.

Statements from R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsNeOfCardLeThree

private theorem columns_injective (n L : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    1 ≤ B.card → B.card ≤ 3 →
      Function.Injective (fun i : Fin L => B.val.map fun b => b ^ (i.val + 1) / n % b) := by
  intro B hpos hle i j h
  apply Fin.ext
  by_contra hne
  exact MetaMathlibExt.repetend_columns_ne_of_card_le_three n L hpos hle
    i.val i.isLt j.val j.isLt hne h

example :
    let B := (Finset.Ico 1 3).filter fun b => Nat.Coprime b 3 ∧ orderOf (b : ZMod 3) = 2
    Function.Injective (fun i : Fin 2 => B.val.map fun b => b ^ (i.val + 1) / 3 % b) := by
  apply columns_injective 3 2 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 2)] <;> decide

example :
    let B := (Finset.Ico 1 8).filter fun b => Nat.Coprime b 8 ∧ orderOf (b : ZMod 8) = 2
    Function.Injective (fun i : Fin 2 => B.val.map fun b => b ^ (i.val + 1) / 8 % b) := by
  apply columns_injective 8 2 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 2)] <;> decide

example :
    let B := (Finset.Ico 1 7).filter fun b => Nat.Coprime b 7 ∧ orderOf (b : ZMod 7) = 3
    Function.Injective (fun i : Fin 3 => B.val.map fun b => b ^ (i.val + 1) / 7 % b) := by
  apply columns_injective 7 3 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 3)] <;> decide

example :
    let B := (Finset.Ico 1 5).filter fun b => Nat.Coprime b 5 ∧ orderOf (b : ZMod 5) = 4
    Function.Injective (fun i : Fin 4 => B.val.map fun b => b ^ (i.val + 1) / 5 % b) := by
  apply columns_injective 5 4 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 4)] <;> decide

example :
    let B := (Finset.Ico 1 9).filter fun b => Nat.Coprime b 9 ∧ orderOf (b : ZMod 9) = 6
    Function.Injective (fun i : Fin 6 => B.val.map fun b => b ^ (i.val + 1) / 9 % b) := by
  apply columns_injective 9 6 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 6)] <;> decide

example :
    let B := (Finset.Ico 1 18).filter fun b => Nat.Coprime b 18 ∧ orderOf (b : ZMod 18) = 6
    Function.Injective (fun i : Fin 6 => B.val.map fun b => b ^ (i.val + 1) / 18 % b) := by
  apply columns_injective 18 6 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 6)] <;> decide

example :
    let B := (Finset.Ico 1 7).filter fun b => Nat.Coprime b 7 ∧ orderOf (b : ZMod 7) = 6
    Function.Injective (fun i : Fin 6 => B.val.map fun b => b ^ (i.val + 1) / 7 % b) := by
  apply columns_injective 7 6 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 6)] <;> decide

example :
    let B := (Finset.Ico 1 14).filter fun b => Nat.Coprime b 14 ∧ orderOf (b : ZMod 14) = 6
    Function.Injective (fun i : Fin 6 => B.val.map fun b => b ^ (i.val + 1) / 14 % b) := by
  apply columns_injective 14 6 <;>
    simp only [orderOf_eq_iff (by decide : 0 < 6)] <;> decide

end MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsNeOfCardLeThree
