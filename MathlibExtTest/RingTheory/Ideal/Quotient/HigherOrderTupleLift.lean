/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLift
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/-!
In the dual numbers over `ZMod 27`, the tuple `(3 + ε, 6)` lifts the quotient tuple
`(3, 6)`. Every quotient cubic is zero, but the mixed cubic with labels `(0, 0, 1)`
is `9ε`. Correcting the first label gives two contributions of `18ε`, not one.
-/

open scoped BigOperators
open Ideal.Quotient

namespace HigherOrderTupleLiftTest

private abbrev B := ZMod 27
private abbrev A := DualNumber B
private abbrev I := TrivSqZeroExt.kerIdeal B B

private theorem square_zero : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq B B

private def body (i : Bool) : B := if i then 6 else 3
private def base (i : Bool) : A := algebraMap B A (body i)
private def correction (i : Bool) : I :=
  ⟨if i then 0 else DualNumber.eps, by
    cases i
    · exact RingHom.mem_ker.mpr rfl
    · exact I.zero_mem⟩
private def raised (i : Bool) : A := base i + (correction i : A)
private def quotientTuple (i : Bool) : A ⧸ I := mk I (base i)
private abbrev mixed : Fin 3 → Bool := ![false, false, true]

private theorem raised_projects (i : Bool) : mk I (raised i) = quotientTuple i := by
  rw [raised, map_add, eq_zero_iff_mem.mpr (correction i).property, add_zero]
  rfl

private theorem corrected (i : Bool) : raised i - (correction i : A) = base i :=
  add_sub_cancel_right _ _

private theorem base_cubics (w : Fin 3 → Bool) : (∏ j, base (w j)) = 0 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_two, ← mul_assoc]
  change algebraMap B A (body (w 0)) * algebraMap B A (body (w 1)) *
    algebraMap B A (body (w 2)) = 0
  rw [← map_mul, ← map_mul]
  have h : body (w 0) * body (w 1) * body (w 2) = 0 := by
    cases h₀ : w 0 <;> cases h₁ : w 1 <;> cases h₂ : w 2 <;> decide
  rw [h, map_zero]

example (w : Fin 3 → Bool) : (∏ j, quotientTuple (w j)) = 0 := by
  change (∏ j, mk I (base (w j))) = 0
  rw [← map_prod, base_cubics, map_zero]

private theorem mixed_value : (∏ j, raised (mixed j)) = (TrivSqZeroExt.inr (9 : B) : A) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_two, ← mul_assoc]
  apply TrivSqZeroExt.ext <;> decide

example : (∏ j, raised (mixed j)) ≠ 0 := by
  rw [mixed_value]
  intro h
  have hs := congrArg (fun x : A ↦ x.snd) h
  exact (by decide : (9 : B) ≠ 0) hs

private def oneReplacement : A := (correction false : A) * (raised false * raised true)

private theorem oneReplacement_value : oneReplacement = (TrivSqZeroExt.inr (18 : B) : A) := by
  apply TrivSqZeroExt.ext <;> decide

private theorem word_equations (w : Fin 3 → Bool) :
    (∏ j, raised (w j)) = wordCorrection raised correction w := by
  have h₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [Fin.prod_univ_succ, Fin.prod_univ_two, ← mul_assoc,
    wordCorrection, Fin.sum_univ_succ, Fin.sum_univ_two]
  change raised (w 0) * raised (w 1) * raised (w 2) =
    (correction (w 0) : A) * (∏ l ∈ Finset.univ.erase (0 : Fin 3), raised (w l)) +
    ((correction (w 1) : A) * (∏ l ∈ Finset.univ.erase (1 : Fin 3), raised (w l)) +
      (correction (w 2) : A) * (∏ l ∈ Finset.univ.erase (2 : Fin 3), raised (w l)))
  rw [h₀, h₁, h₂, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> apply TrivSqZeroExt.ext <;> decide

private theorem mixed_correction : wordCorrection raised correction mixed =
    oneReplacement + oneReplacement := by
  have h₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  rw [wordCorrection, Fin.sum_univ_succ, Fin.sum_univ_two]
  change (correction false : A) * (∏ l ∈ Finset.univ.erase (0 : Fin 3), raised (mixed l)) +
    ((correction false : A) * (∏ l ∈ Finset.univ.erase (1 : Fin 3), raised (mixed l)) +
      0 * (∏ l ∈ Finset.univ.erase (2 : Fin 3), raised (mixed l))) = _
  rw [h₀, h₁, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), zero_mul, add_zero]
  rfl

example : wordCorrection raised correction mixed ≠ oneReplacement := by
  rw [mixed_correction, oneReplacement_value]
  intro h
  have hs := congrArg (fun x : A ↦ x.snd) h
  exact (by decide : (18 : B) + 18 ≠ 18) hs

example : quotientTuple false * quotientTuple false ≠ 0 := by
  intro hz
  have hm : base false * base false ∈ I := by
    apply eq_zero_iff_mem.mp
    rw [map_mul]
    exact hz
  have hf := RingHom.mem_ker.mp hm
  exact (by decide : (3 : B) * 3 ≠ 0) hf

example : ∃ t : Bool → I, ∀ w : Fin 3 → Bool,
    (∏ j, raised (w j)) = wordCorrection raised t w :=
  (exists_word_zero_lift_iff 2 square_zero quotientTuple raised raised_projects).mp
    ⟨base, fun _ ↦ rfl, base_cubics⟩

example : raised false - base false = (DualNumber.eps : A) ∧ raised true - base true = 0 := by
  constructor
  · exact add_sub_cancel_left _ _
  · exact add_sub_cancel_left _ _

example : ∃ b : Bool → A, (∀ i, mk I (b i) = quotientTuple i) ∧
    ∀ w : Fin 3 → Bool, (∏ j, b (w j)) = 0 :=
  (exists_word_zero_lift_iff 2 square_zero quotientTuple raised raised_projects).mpr
    ⟨correction, word_equations⟩

example : raised false - (correction false : A) = algebraMap B A 3 := corrected false
example : raised true - (correction true : A) = algebraMap B A 6 := corrected true

example : (∏ j, (raised (mixed j) - (correction (mixed j) : A))) = 0 :=
  (word_zero_lift_of_correction 2 square_zero raised correction word_equations).2 mixed

example : mk I (raised false - (correction false : A)) = quotientTuple false :=
  ((word_zero_lift_of_correction 2 square_zero raised correction word_equations).1 false).trans
    (raised_projects false)

example : mk I (raised true - (correction true : A)) = quotientTuple true :=
  ((word_zero_lift_of_correction 2 square_zero raised correction word_equations).1 true).trans
    (raised_projects true)

end HigherOrderTupleLiftTest
