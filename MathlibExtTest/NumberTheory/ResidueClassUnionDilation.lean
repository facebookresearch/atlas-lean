/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Basic
import MathlibExt.NumberTheory.ResidueClassUnionDilation

open Finset

private def modulus : Bool → ℕ
  | false => 4
  | true => 6

private def residue : Bool → ℤ
  | false => -1
  | true => 2

private def union (a : ℤ) : Finset ℕ :=
  univ.biUnion fun i => (range 12).filter fun (x : ℕ) => (x : ℤ) ≡ a * residue i [ZMOD ↑(modulus i)]

private theorem modulus_dvd (i : Bool) : modulus i ∣ 12 := by cases i <;> decide

example :
    (univ.biUnion fun i : Bool => (range 12).filter fun (x : ℕ) => (x : ℤ) ≡ 0 [ZMOD ↑(modulus i)]).card ≤
      (union (-2)).card :=
  card_biUnion_filter_modEq_zero_le modulus_dvd residue (-2)

example : (union (-2)).card ≤ (union 5).card :=
  card_biUnion_filter_modEq_le_of_coprime modulus_dvd residue (-2) (u := 5) (by decide)

example : (union 5).card = (union 7).card :=
  card_biUnion_filter_modEq_eq_of_coprime modulus_dvd residue (u := 5) (v := 7) (by decide) (by decide)

example : union 0 = {0, 4, 6, 8} := by decide

example : union (-2) = {2, 6, 8, 10} := by decide

example : union 5 = {3, 4, 7, 10, 11} := by decide

example : ¬ Nat.Coprime 2 12 ∧ (union (-2)).card < (union 5).card := by decide

example (a : ℤ) :
    (univ.biUnion fun i : Fin 0 => (range 12).filter fun (x : ℕ) => (x : ℤ) ≡ a * (i : ℕ) [ZMOD 4]).card = 0 := by
  simp

example (a b : ℤ) :
    (univ.biUnion fun _ : Bool => (range 0).filter fun (x : ℕ) => (x : ℤ) ≡ a * b [ZMOD 0]).card ≤
      (univ.biUnion fun _ : Bool => (range 0).filter fun (x : ℕ) => (x : ℤ) ≡ (1 : ℤ) * b [ZMOD 0]).card :=
  card_biUnion_filter_modEq_le_of_coprime (fun _ : Bool => dvd_refl 0) (fun _ => b) a (u := 1) (by decide)
