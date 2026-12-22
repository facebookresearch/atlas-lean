/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Higher-word lift fibers over a product quotient

The lift fiber for a tuple in the quotient by a product ideal is the product of the two
factor lift fibers. Both the quotient equations and the vanishing of word products are
coordinatewise. The comparison does not require square-zero hypotheses; in the square-zero
case, the product ideal is itself square-zero.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Ideal.Quotient

variable {A B ι : Type*} [CommRing A] [CommRing B]

/-- The first isomorphism theorem for the product of the two quotient maps. -/
def prodIdealQuotientEquiv (I : Ideal A) (J : Ideal B) :
    (A × B) ⧸ (I.prod J) ≃+* (A ⧸ I) × (B ⧸ J) := by
  let f := (mk I).prodMap (mk J)
  have hk : RingHom.ker f = I.prod J := by
    rw [show f = (mk I).prodMap (mk J) from rfl, RingHom.ker_prodMap, Ideal.mk_ker, Ideal.mk_ker]
  exact (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := f) (mk_surjective.prodMap mk_surjective))

/-- On a product representative the quotient comparison applies the native quotient maps. -/
@[simp]
theorem prodIdealQuotientEquiv_mk (I : Ideal A) (J : Ideal B) (a : A × B) :
    prodIdealQuotientEquiv I J (mk (I.prod J) a) = (mk I a.1, mk J a.2) := by
  unfold prodIdealQuotientEquiv
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk (f := (mk I).prodMap (mk J))
    (mk_surjective.prodMap mk_surjective) a

/-- The product of two square-zero ideals is square-zero. -/
theorem prod_ideal_sq_eq_bot {I : Ideal A} {J : Ideal B} (hi : I ^ 2 = ⊥) (hj : J ^ 2 = ⊥) :
    (I.prod J) ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change a.1 ∈ I ∧ a.2 ∈ J at ha
  change b.1 ∈ I ∧ b.2 ∈ J at hb
  have h₁ := Ideal.mul_mem_mul ha.1 hb.1
  have h₂ := Ideal.mul_mem_mul ha.2 hb.2
  rw [← pow_two, hi, Ideal.mem_bot] at h₁
  rw [← pow_two, hj, Ideal.mem_bot] at h₂
  exact Ideal.mem_bot.mpr (Prod.ext h₁ h₂)

/-- A joint lift across a product quotient is exactly a pair of factor lifts with the same
word-length vanishing condition. No existence of either factor lift is assumed. -/
def wordLiftProdEquiv (k : ℕ) (I : Ideal A) (J : Ideal B) (q : ι → (A × B) ⧸ (I.prod J)) :
    {a : ι → A × B // (∀ i, mk (I.prod J) (a i) = q i) ∧
      ∀ w : Fin (k + 1) → ι, (∏ j, a (w j)) = 0} ≃
    {a : ι → A // (∀ i, mk I (a i) = (prodIdealQuotientEquiv I J (q i)).1) ∧
      ∀ w : Fin (k + 1) → ι, (∏ j, a (w j)) = 0} ×
    {b : ι → B // (∀ i, mk J (b i) = (prodIdealQuotientEquiv I J (q i)).2) ∧
      ∀ w : Fin (k + 1) → ι, (∏ j, b (w j)) = 0} where
  toFun a :=
    ⟨⟨fun i ↦ (a.1 i).1, fun i ↦ by
        have h := congrArg (prodIdealQuotientEquiv I J) (a.2.1 i)
        rw [prodIdealQuotientEquiv_mk] at h
        exact congrArg Prod.fst h,
      fun w ↦ by
        change (∏ j, (RingHom.fst A B) (a.1 (w j))) = 0
        rw [← map_prod, a.2.2 w, map_zero]⟩,
     ⟨fun i ↦ (a.1 i).2, fun i ↦ by
        have h := congrArg (prodIdealQuotientEquiv I J) (a.2.1 i)
        rw [prodIdealQuotientEquiv_mk] at h
        exact congrArg Prod.snd h,
      fun w ↦ by
        change (∏ j, (RingHom.snd A B) (a.1 (w j))) = 0
        rw [← map_prod, a.2.2 w, map_zero]⟩⟩
  invFun p := ⟨fun i ↦ (p.1.1 i, p.2.1 i), fun i ↦ by
    apply (prodIdealQuotientEquiv I J).injective
    rw [prodIdealQuotientEquiv_mk]
    exact Prod.ext (p.1.2.1 i) (p.2.2.1 i), fun w ↦ by
    apply Prod.ext
    · change (RingHom.fst A B) (∏ j, (p.1.1 (w j), p.2.1 (w j))) = 0
      rw [map_prod]
      exact p.1.2.2 w
    · change (RingHom.snd A B) (∏ j, (p.1.1 (w j), p.2.1 (w j))) = 0
      rw [map_prod]
      exact p.2.2.2 w⟩
  left_inv a := Subtype.ext (funext fun _ ↦ Prod.eta _)
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

end Ideal.Quotient
