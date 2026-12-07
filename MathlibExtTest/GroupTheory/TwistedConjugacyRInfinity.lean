/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.GroupTheory.TwistedConjugacyRInfinity

/-! # Tests for property R∞ -/

namespace MathlibExtTest.GroupTheory.TwistedConjugacyRInfinity

open MathlibExt.GroupTheory.TwistedConjugacy
open MathlibExt.GroupTheory.TrivialCentreTwistedClassKourovka18Problem15Wanted (twistedUnitClass)
open Multiplicative (ofAdd toAdd)

private abbrev Z := Multiplicative ℤ
private abbrev negAut : MulAut Z := (AddEquiv.neg ℤ).toMultiplicative

-- The witness equation is y = x - 2w, so the difference is even.
private theorem neg_relation (x y : Z) :
    Quotient.mk (twistedConjugacySetoid negAut) x =
        Quotient.mk (twistedConjugacySetoid negAut) y ↔
      (x.toAdd : ZMod 2) = (y.toAdd : ZMod 2) := by
  rw [mk_eq_mk_iff, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨w, h⟩
    change -w.toAdd + x.toAdd + -w.toAdd = y.toAdd at h
    exact ⟨-w.toAdd, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨ofAdd (-k), toAdd.injective ?_⟩
    change -(-k) + x.toAdd + -(-k) = y.toAdd
    omega

private def parity : Quotient (twistedConjugacySetoid negAut) → ZMod 2 :=
  Quotient.lift (fun x : Z ↦ (x.toAdd : ZMod 2))
    (fun x y h ↦ (neg_relation x y).1 (Quotient.sound h))

private theorem parity_bijective : Function.Bijective parity := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun x y h ↦ (neg_relation x y).2 h
  · intro r
    exact ⟨Quotient.mk _ (ofAdd (r.val : ℤ)), by
      change ((r.val : ℤ) : ZMod 2) = r
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private noncomputable def parityEquiv : Quotient (twistedConjugacySetoid negAut) ≃ ZMod 2 :=
  Equiv.ofBijective parity parity_bijective

example : Nat.card (Quotient (twistedConjugacySetoid negAut)) = 2 :=
  (Nat.card_congr parityEquiv).trans (by simp)

-- Under the identity every integer is its own class, so checking just one
-- automorphism for infinitude would give the wrong answer for ℤ.
private theorem id_classes_infinite :
    Infinite (Quotient (twistedConjugacySetoid (MulEquiv.refl Z))) := by
  refine Infinite.of_injective (Quotient.mk _) ?_
  intro x y h
  obtain ⟨w, hw⟩ := (mk_eq_mk_iff (MulEquiv.refl Z) x y).1 h
  exact (by simpa [mul_comm w x] using hw)

example : ¬ HasRInfinity Z :=
  not_hasRInfinity_iff.2 ⟨negAut, Finite.of_equiv (ZMod 2) parityEquiv.symm⟩

example : Infinite (Quotient (twistedConjugacySetoid
    ((MulAut.conj (ofAdd (3 : ℤ))).trans (MulEquiv.refl Z)))) :=
  (infinite_conj_trans_iff (MulEquiv.refl Z) (ofAdd (3 : ℤ))).2 id_classes_infinite

-- The trivial group has exactly one class, not zero, for every automorphism.
example (φ : MulAut PUnit) : Nat.card (Quotient (twistedConjugacySetoid φ)) = 1 := by
  let : Subsingleton (Quotient (twistedConjugacySetoid φ)) :=
    Function.Surjective.subsingleton (Quotient.mk_surjective :
      Function.Surjective (Quotient.mk (twistedConjugacySetoid φ)))
  exact Nat.card_unique

-- The statement and quotient API also apply to groups above the lowest universe.
example : ¬ HasRInfinity (ULift.{1} PUnit) :=
  not_hasRInfinity_iff.2 ⟨MulEquiv.refl _, inferInstance⟩

private abbrev S3 := Equiv.Perm (Fin 3)
private def g : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
private def a : S3 := Equiv.swap 0 1

-- With φ = conj g, g has a singleton class. In the opposite-side convention,
-- conjugating g with the witness a instead gives 1.
example : Quotient.mk (twistedConjugacySetoid (MulAut.conj g)) g ≠ Quotient.mk _ 1 := by
  intro h
  obtain ⟨w, hw⟩ := (mk_eq_mk_iff (MulAut.conj g) g 1).1 h
  have hg : g = 1 := by simpa [MulAut.conj_apply, mul_assoc] using hw
  exact (by decide : g 0 ≠ (1 : S3) 0) (congrFun (congrArg Equiv.toFun hg) 0)

-- In the Kourovka convention the witness a yields g; in the page's convention
-- the same witness yields g⁻¹. The bridge must take the inverse of the representative.
example : g ∈ twistedUnitClass (MulAut.conj g) := by
  have h : Quotient.mk (twistedConjugacySetoid (MulAut.conj g)) 1 = Quotient.mk _ g⁻¹ :=
    (mk_eq_mk_iff _ _ _).2 ⟨a, by
      apply Equiv.ext
      exact (by decide : ∀ i : Fin 3, (MulAut.conj g a * 1 * a⁻¹) i = g⁻¹ i)⟩
  simpa only [inv_inv] using (mk_one_eq_mk_iff_inv_mem _ _).1 h

-- A noncommuting pair distinguishes left multiplication by g from right multiplication.
example : quotientEquivTransConj (MulAut.conj a) g (Quotient.mk _ a) ≠
    Quotient.mk _ (a * g) := by
  rw [quotientEquivTransConj_mk]
  intro h
  obtain ⟨w, hw⟩ := (mk_eq_mk_iff _ _ _).1 h
  have hφ : (MulAut.conj a).trans (MulAut.conj g) = MulAut.conj (g * a) := by
    ext x
    simp [MulAut.conj_apply, mul_assoc]
  rw [hφ] at hw
  have he : g * a = a * g := by simpa [MulAut.conj_apply, mul_assoc] using hw
  exact (by decide : (g * a) 0 ≠ (a * g) 0)
    (congrFun (congrArg Equiv.toFun he) 0)

end MathlibExtTest.GroupTheory.TwistedConjugacyRInfinity
