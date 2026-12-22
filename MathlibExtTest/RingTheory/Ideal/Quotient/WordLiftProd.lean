/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.WordLiftProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.Ring

/-! # Cubic product lift fibers with a mixed obstruction in one factor -/

noncomputable section

open Ideal.Quotient
open scoped BigOperators

namespace WordLiftProdTest

private abbrev A := ZMod 27
private abbrev B := DualNumber (ZMod 8)
private def I : Ideal A := Ideal.span {9}
private def two : B := TrivSqZeroExt.inl (2 : ZMod 8)
private def eps : B := TrivSqZeroExt.inr (1 : ZMod 8)
private def defect : B := TrivSqZeroExt.inr (4 : ZMod 8)
private def J : Ideal B := Ideal.span {defect}
private abbrev P := I.prod J

private theorem i_sq : I ^ 2 = ⊥ := by
  rw [I, Ideal.span_singleton_pow, show (9 : A) ^ 2 = 0 by decide, Ideal.span_singleton_zero]

private theorem defect_sq : defect * defect = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
private theorem j_sq : J ^ 2 = ⊥ := by
  rw [J, Ideal.span_singleton_pow, pow_two, defect_sq, Ideal.span_singleton_zero]

example : P ^ 2 = ⊥ := prod_ideal_sq_eq_bot i_sq j_sq

private theorem two_cube : two * two * two = 0 := by
  apply TrivSqZeroExt.ext
  · change (2 : ZMod 8) * 2 * 2 = 0
    decide
  · rfl

private theorem eps_sq : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem mixed_read : two * two * eps = defect := by
  apply TrivSqZeroExt.ext
  · rfl
  · change (2 : ZMod 8) * 2 * 1 + 0 * 0 = 4
    decide

private theorem defect_ne : defect ≠ 0 := by
  intro h
  exact (by decide : (4 : ZMod 8) ≠ 0) (congrArg (fun b : B ↦ b.snd) h)

private theorem two_defect : two * defect = 0 := by
  apply TrivSqZeroExt.ext
  · rfl
  · change (2 : ZMod 8) * 4 + 0 * 0 = 0
    decide

private theorem eps_defect : eps * defect = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private def left (i : Bool) : A := if i then 6 else 3
private def right (i : Bool) : B := if i then eps else 0
private def q (i : Bool) : (A × B) ⧸ P := mk P (left i, right i)

private theorem left_words (w : Fin 3 → Bool) : (∏ j, left (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> decide

private theorem right_words (w : Fin 3 → Bool) : (∏ j, right (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> simp [right, eps_sq]

private def pairedLift : {a : Bool → A × B // (∀ i, mk P (a i) = q i) ∧
    ∀ w : Fin 3 → Bool, (∏ j, a (w j)) = 0} :=
  ⟨fun i ↦ (left i, right i), fun _ ↦ rfl, fun w ↦ by
    apply Prod.ext
    · change (RingHom.fst A B) (∏ j, (left (w j), right (w j))) = 0
      rw [map_prod]
      exact left_words w
    · change (RingHom.snd A B) (∏ j, (left (w j), right (w j))) = 0
      rw [map_prod]
      exact right_words w⟩

example : (wordLiftProdEquiv 2 I J q pairedLift).1.1 false = 3 ∧
    (wordLiftProdEquiv 2 I J q pairedLift).2.1 false = 0 := ⟨rfl, rfl⟩

private theorem q_read (i : Bool) : prodIdealQuotientEquiv I J (q i) =
    (mk I (left i), mk J (right i)) := prodIdealQuotientEquiv_mk I J _

example : ((wordLiftProdEquiv 2 I J q).symm
    (⟨left, fun i ↦ (congrArg Prod.fst (q_read i)).symm, left_words⟩,
     ⟨right, fun i ↦ (congrArg Prod.snd (q_read i)).symm, right_words⟩)).1 true = (6, eps) := rfl

private def bad (i : Bool) : B := if i then eps else two
private def badQ (i : Bool) : (A × B) ⧸ P := mk P (left i, bad i)
private abbrev mixedWord : Fin 3 → Bool := ![false, false, true]

private theorem badRight_words (w : Fin 3 → Bool) : (∏ j, mk J (bad (w j))) = 0 := by
  rw [← map_prod, Fin.prod_univ_three]
  have hm : mk J (two * two * eps) = 0 := by
    rw [mixed_read]
    exact eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h₁ : two * eps * two = two * two * eps := by ring
  have h₂ : eps * two * two = two * two * eps := by ring
  have h₃ : two * eps * eps = 0 := by rw [mul_assoc, eps_sq, mul_zero]
  have h₄ : eps * two * eps = 0 := by rw [mul_comm eps two, h₃]
  cases w 0 <;> cases w 1 <;> cases w 2 <;>
    simp [bad, two_cube, eps_sq, hm, h₁, h₂, h₃, h₄]

example (w : Fin 3 → Bool) : (∏ j, badQ (w j)) = 0 := by
  apply (prodIdealQuotientEquiv I J).injective
  rw [map_prod, map_zero]
  simp only [badQ, prodIdealQuotientEquiv_mk]
  apply Prod.ext
  · change (RingHom.fst (A ⧸ I) (B ⧸ J)) (∏ j, (mk I (left (w j)), mk J (bad (w j)))) = 0
    rw [map_prod]
    change (∏ j, mk I (left (w j))) = 0
    rw [← map_prod, left_words, map_zero]
  · change (RingHom.snd (A ⧸ I) (B ⧸ J)) (∏ j, (mk I (left (w j)), mk J (bad (w j)))) = 0
    rw [map_prod]
    exact badRight_words w

private theorem annihilates (t : B) (ht : t ∈ J) : two * t = 0 ∧ eps * t = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ht
  simp only [← mul_assoc, two_defect, eps_defect, zero_mul, and_self]

private theorem right_mixed_of_representatives (r : Bool → B)
    (hr : ∀ i, mk J (r i) = mk J (bad i)) : (∏ j, r (mixedWord j)) = defect := by
  have h₀ : r false - two ∈ J := eq_zero_iff_mem.mp (by rw [map_sub, hr false]; exact sub_self _)
  have h₁ : r true - eps ∈ J := eq_zero_iff_mem.mp (by rw [map_sub, hr true]; exact sub_self _)
  have h₀₀ : (r false - two) * (r false - two) ∈ J ^ 2 := by
    simpa only [pow_two] using Ideal.mul_mem_mul h₀ h₀
  rw [j_sq, Ideal.mem_bot] at h₀₀
  have hsq : r false * r false = two * two := by
    calc
      _ = two * two + (two * (r false - two) + two * (r false - two)) +
          (r false - two) * (r false - two) := by ring
      _ = _ := by simp only [(annihilates _ h₀).1, h₀₀, add_zero]
  rw [Fin.prod_univ_three]
  change r false * r false * r true = defect
  rw [hsq, ← mixed_read]
  have hz : two * two * (r true - eps) = 0 := by
    rw [mul_assoc, (annihilates _ h₁).1, mul_zero]
  rwa [mul_sub, sub_eq_zero] at hz

example : Nonempty {a : Bool → A //
    (∀ i, mk I (a i) = (prodIdealQuotientEquiv I J (badQ i)).1) ∧
    ∀ w : Fin 3 → Bool, (∏ j, a (w j)) = 0} :=
  ⟨⟨left, fun i ↦ (congrArg Prod.fst (prodIdealQuotientEquiv_mk I J (left i, bad i))).symm,
    left_words⟩⟩

example : ¬ Nonempty {a : Bool → A × B // (∀ i, mk P (a i) = badQ i) ∧
    ∀ w : Fin 3 → Bool, (∏ j, a (w j)) = 0} := by
  rintro ⟨a⟩
  let factor := (wordLiftProdEquiv 2 I J badQ a).2
  have hr : ∀ i, mk J (factor.1 i) = mk J (bad i) := fun i ↦ by
    simpa only [badQ, prodIdealQuotientEquiv_mk] using factor.2.1 i
  exact defect_ne ((right_mixed_of_representatives factor.1 hr).symm.trans (factor.2.2 mixedWord))

end WordLiftProdTest
