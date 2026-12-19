/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.WordLiftPi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-! # Cubic lifts in three unequal residue rings and the empty family -/

noncomputable section

open Ideal.Quotient
open scoped BigOperators

namespace WordLiftPiTest

private def modulus (j : Fin 3) : ℕ := if j = 0 then 27 else if j = 1 then 8 else 81
private abbrev R (j : Fin 3) := ZMod (modulus j)
private def generator (j : Fin 3) : R j := if j = 0 then 9 else if j = 1 then 4 else 27
private def I (j : Fin 3) : Ideal (R j) := Ideal.span {generator j}
private def good (j : Fin 3) : R j := if j = 0 then 3 else if j = 1 then 2 else 9
private def bad (j : Fin 3) : R j := if j = 0 then 3 else if j = 1 then 2 else 3

private theorem generator_sq (j : Fin 3) : generator j ^ 2 = 0 := by
  fin_cases j <;> decide

example : Ideal.pi I ^ 2 = ⊥ :=
  pi_ideal_sq_eq_bot I fun j ↦ by
    rw [I, Ideal.span_singleton_pow, generator_sq, Ideal.span_singleton_zero]

private theorem good_cube (j : Fin 3) : good j * good j * good j = 0 := by
  fin_cases j <;> decide

private def q (_ : Bool) : (∀ j, R j) ⧸ Ideal.pi I := mk (Ideal.pi I) good
private abbrev Fiber := {a : Bool → ∀ j, R j // (∀ i, mk (Ideal.pi I) (a i) = q i) ∧
  ∀ w : Fin 3 → Bool, (∏ l, a (w l)) = 0}

private def lift : Fiber := ⟨fun _ ↦ good, fun _ ↦ rfl, fun _ ↦ by
  rw [Fin.prod_univ_three]
  exact funext good_cube⟩

example : (wordLiftPiEquiv 2 I q lift 0).1 false = 3 ∧
    (wordLiftPiEquiv 2 I q lift 1).1 false = 2 ∧
    (wordLiftPiEquiv 2 I q lift 2).1 false = 9 := ⟨rfl, rfl, rfl⟩

private def factorLifts (j : Fin 3) :
    {a : Bool → R j // (∀ i, mk (I j) (a i) = piIdealQuotientEquiv I (q i) j) ∧
      ∀ w : Fin 3 → Bool, (∏ l, a (w l)) = 0} :=
  ⟨fun _ ↦ good j, fun _ ↦ (piIdealQuotientEquiv_mk I good j).symm,
    fun _ ↦ by rw [Fin.prod_univ_three]; exact good_cube j⟩

example : ((wordLiftPiEquiv 2 I q).symm factorLifts).1 true 0 = 3 ∧
    ((wordLiftPiEquiv 2 I q).symm factorLifts).1 true 1 = 2 ∧
    ((wordLiftPiEquiv 2 I q).symm factorLifts).1 true 2 = 9 := ⟨rfl, rfl, rfl⟩

private def badQ (_ : Bool) : (∀ j, R j) ⧸ Ideal.pi I := mk (Ideal.pi I) bad

private theorem bad_cube_mem (j : Fin 3) : bad j ^ 3 ∈ I j := by
  fin_cases j
  · change bad 0 ^ 3 ∈ I 0
    rw [show bad 0 ^ 3 = 0 by decide]
    exact (I 0).zero_mem
  · change bad 1 ^ 3 ∈ I 1
    rw [show bad 1 ^ 3 = 0 by decide]
    exact (I 1).zero_mem
  · change bad 2 ^ 3 ∈ I 2
    have h : bad 2 ^ 3 = generator 2 := by decide
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)

example (w : Fin 3 → Bool) : (∏ l, badQ (w l)) = 0 := by
  change (∏ _ : Fin 3, mk (Ideal.pi I) bad) = 0
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, eq_zero_iff_mem]
  exact (Ideal.mem_pi I (bad ^ 3)).mpr bad_cube_mem

private def reduce : R 2 →+* ZMod 27 := ZMod.castHom (by decide : 27 ∣ 81) _

private theorem vanish_last (r : R 2) (hr : r ∈ I 2) : reduce r = 0 := by
  have h : I 2 ≤ RingHom.ker reduce := Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (show reduce (generator 2) = 0 by decide))
  exact h hr

private def lastQuotient : R 2 ⧸ I 2 →+* ZMod 27 :=
  Ideal.Quotient.lift (I 2) reduce vanish_last

private theorem lastQuotient_mk (a : R 2) : lastQuotient (mk (I 2) a) = reduce a :=
  Ideal.Quotient.lift_mk _ _ _

example : lastQuotient (mk (I 2) (bad 2)) = 3 :=
  (lastQuotient_mk _).trans (by decide)

private theorem last_has_no_lift (a : R 2) (ha : mk (I 2) a = mk (I 2) (bad 2)) : a ^ 3 ≠ 0 := by
  have ht : a - (3 : R 2) ∈ I 2 := by
    apply eq_zero_iff_mem.mp
    rw [map_sub, ha]
    exact sub_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ht
  have ha' : a = 3 + 27 * r := by
    calc
      a = 3 + (a - 3) := by ring
      _ = 3 + 27 * r := congrArg (3 + ·) hr
  have h₁ : (3 : R 2) * 27 = 0 := by decide
  have h₂ : (27 : R 2) ^ 2 = 0 := by decide
  have h₃ : (9 : R 2) * 27 = 0 := by decide
  have hsq : (3 + 27 * r) ^ 2 = 9 := by
    calc
      _ = 3 ^ 2 + 2 * ((3 : R 2) * 27) * r + 27 ^ 2 * r ^ 2 := by ring
      _ = _ := by rw [h₁, h₂, mul_zero, zero_mul, zero_mul, add_zero, add_zero]; decide
  rw [ha', pow_succ, hsq, mul_add, ← mul_assoc, h₃, zero_mul, add_zero]
  decide

example : ¬ Nonempty {a : Bool → ∀ j, R j // (∀ i, mk (Ideal.pi I) (a i) = badQ i) ∧
    ∀ w : Fin 3 → Bool, (∏ l, a (w l)) = 0} := by
  rintro ⟨a⟩
  let last := wordLiftPiEquiv 2 I badQ a 2
  have he : mk (I 2) (last.1 false) = mk (I 2) (bad 2) :=
    (last.2.1 false).trans (piIdealQuotientEquiv_mk I bad 2)
  have hz := last.2.2 (fun _ ↦ false)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hz
  exact last_has_no_lift _ he hz

example (q₀ : Bool → ((_: Empty) → ℤ) ⧸ Ideal.pi (fun _ : Empty ↦ (⊥ : Ideal ℤ))) :
    Unique {a : Bool → (_ : Empty) → ℤ //
      (∀ i, mk (Ideal.pi (fun _ : Empty ↦ (⊥ : Ideal ℤ))) (a i) = q₀ i) ∧
      ∀ w : Fin 3 → Bool, (∏ l, a (w l)) = 0} where
  default := (wordLiftPiEquiv 2 (fun _ : Empty ↦ (⊥ : Ideal ℤ)) q₀).symm (fun j ↦ j.elim)
  uniq _ := Subtype.ext (funext fun _ ↦ funext fun j ↦ j.elim)

end WordLiftPiTest
