/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.UnitSquare

/-!
# Exact pointwise reconstruction of pseudofunctor equivalences

The existing pointwiseEquivalence constructor keeps the supplied inverse,
unit and counit. Its inverse naturality is the actual mate of the forward
square. Applied to the point adjunctions of an existing complete equivalence,
that mate is the existing inverse square, and modification extensionality
recovers the entire original unit/counit records. No adjointification or
neutral-cap premise is used.
-/

@[expose] public section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- Complete strong-transformation equality through freely quantified PF endpoints. -/
theorem Pseudofunctor.StrongTrans.heq_of_data {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ B}
    (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    (eta : P₀ ⟶ Q₀) (theta : P₁ ⟶ Q₁)
    (hApp : ∀ a, HEq (eta.app a) (theta.app a))
    (hNat : ∀ {a b : A} (f : a ⟶ b), HEq (eta.naturality f) (theta.naturality f)) :
    HEq eta theta := by
  cases hP
  cases hQ
  apply heq_of_eq
  exact StrongTrans.ext (fun a => eq_of_heq (hApp a)) (fun {_ _} f => hNat f)

/-- Entire native modification Isos are retained by their actual component Isos. -/
theorem Pseudofunctor.StrongTrans.modificationIso_heq_of_components {P Q : A ⥤ᵖ B}
    {eta₀ theta₀ eta₁ theta₁ : P ⟶ Q}
    (hEta : eta₀ = eta₁) (hTheta : theta₀ = theta₁)
    (E : eta₀ ≅ theta₀) (F : eta₁ ≅ theta₁)
    (hApp : ∀ a, HEq (Pseudofunctor.modIsoApp E a) (Pseudofunctor.modIsoApp F a)) :
    HEq E F := by
  cases hEta
  cases hTheta
  apply heq_of_eq
  apply Iso.ext
  apply StrongTrans.homCategory.ext
  intro a
  exact congrArg Iso.hom (eq_of_heq (hApp a))

/-- All four original adjoint fields are retained, including whole cap modifications. -/
theorem Bicategory.Equivalence.eq_of_data_components {P Q : A ⥤ᵖ B}
    (E F : Bicategory.Equivalence P Q)
    (hHom : E.hom = F.hom) (hInv : E.inv = F.inv)
    (hUnit : ∀ a, HEq (Pseudofunctor.modIsoApp E.unit a) (Pseudofunctor.modIsoApp F.unit a))
    (hCounit : ∀ a, HEq (Pseudofunctor.modIsoApp E.counit a) (Pseudofunctor.modIsoApp F.counit a)) :
    E = F := by
  have hU := Pseudofunctor.StrongTrans.modificationIso_heq_of_components rfl
    (congrArg₂ (fun (alpha : P ⟶ Q) (beta : Q ⟶ P) => alpha ≫ beta) hHom hInv)
    E.unit F.unit hUnit
  have hC := Pseudofunctor.StrongTrans.modificationIso_heq_of_components
    (congrArg₂ (fun (alpha : P ⟶ Q) (beta : Q ⟶ P) => beta ≫ alpha) hHom hInv)
    rfl E.counit F.counit hCounit
  exact Bicategory.Equivalence.eq_of_fields E F hHom hInv hU hC

/-- Actual mates recover the whole inverse transformation of the given full equivalence. -/
theorem Pseudofunctor.StrongTrans.pointwiseInverse_appEquiv {P Q : A ⥤ᵖ B}
    (E : Bicategory.Equivalence P Q) :
    StrongTrans.pointwiseInverse E.hom (fun a => Bicategory.Equivalence.appEquiv E a)
        (fun _ => rfl) = E.inv := by
  let e : ∀ a, Bicategory.Equivalence (P.obj a) (Q.obj a) :=
    fun a => Bicategory.Equivalence.appEquiv E a
  let hApp : ∀ a, (e a).hom = E.hom.app a := fun _ => rfl
  let R : StrongTrans Q P := StrongTrans.pointwiseInverse E.hom e hApp
  have hComponents : ∀ a, R.app a = E.inv.app a := by
    intro a
    rfl
  have hNaturality : ∀ {a b : A} (f : a ⟶ b),
      HEq (R.naturality f) (E.inv.naturality f) := by
    intro a b f
    apply heq_of_eq
    apply Iso.ext_inv
    let N := StrongTrans.pointwiseForwardNaturalityIso E.hom e hApp f
    have hN : N = E.hom.naturality f := by
      dsimp only [N, e, hApp, StrongTrans.pointwiseForwardNaturalityIso,
        Bicategory.Equivalence.appEquiv]
      simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    have hMate := StrongTrans.pointwiseInverseNaturalityIso_inv E.hom e hApp f
    change (StrongTrans.pointwiseInverseNaturalityIso E.hom e hApp f).inv =
      (E.inv.naturality f).inv
    exact hMate.trans
      ((congrArg
        (Bicategory.mateEquiv (e a).toAdjunction (e b).toAdjunction)
        (congrArg Iso.hom hN)).trans (Bicategory.Equivalence.appEquiv_mateEquiv E f))
  exact StrongTrans.ext (η := R) (θ := E.inv) hComponents hNaturality

/-- The actual pointwise constructor fixes the entire given complete adjoint equivalence. -/
theorem Pseudofunctor.StrongTrans.pointwiseEquivalence_appEquiv {P Q : A ⥤ᵖ B}
    (E : Bicategory.Equivalence P Q) :
    StrongTrans.pointwiseEquivalence E.hom (fun a => Bicategory.Equivalence.appEquiv E a)
        (fun _ => rfl) = E := by
  let F := StrongTrans.pointwiseEquivalence E.hom
    (fun a => Bicategory.Equivalence.appEquiv E a) (fun _ => rfl)
  have hInv : F.inv = E.inv := Pseudofunctor.StrongTrans.pointwiseInverse_appEquiv E
  apply Bicategory.Equivalence.eq_of_data_components F E rfl hInv
  · intro a
    let e := Bicategory.Equivalence.appEquiv E a
    change HEq (e.unit ≪≫ eqToIso (rfl : e.hom ≫ e.inv = e.hom ≫ e.inv)) e.unit
    apply heq_of_eq
    simp only [eqToIso_refl, Iso.trans_refl]
  · intro a
    let e := Bicategory.Equivalence.appEquiv E a
    change HEq (eqToIso (rfl : e.inv ≫ e.hom = e.inv ≫ e.hom) ≪≫ e.counit) e.counit
    apply heq_of_eq
    simp only [eqToIso_refl, Iso.refl_trans]

private theorem Pseudofunctor.StrongTrans.pointwiseEquivalence_congr {P Q : A ⥤ᵖ B}
    (alpha beta : P ⟶ Q) (e f : ∀ a, Bicategory.Equivalence (P.obj a) (Q.obj a))
    (hAlpha : alpha = beta) (hPoint : e = f)
    (he : ∀ a, (e a).hom = alpha.app a) (hf : ∀ a, (f a).hom = beta.app a) :
    StrongTrans.pointwiseEquivalence alpha e he =
      StrongTrans.pointwiseEquivalence beta f hf := by
  cases hAlpha
  cases hPoint
  rfl

/-- Whole forward transformation and actual full point adjunctions determine
the entire equivalence. -/
theorem Bicategory.Equivalence.eq_of_hom_appEquiv {P Q : A ⥤ᵖ B}
    (E F : Bicategory.Equivalence P Q) (hHom : E.hom = F.hom)
    (hPoint : ∀ a, Bicategory.Equivalence.appEquiv E a = Bicategory.Equivalence.appEquiv F a) :
    E = F :=
  (Pseudofunctor.StrongTrans.pointwiseEquivalence_appEquiv E).symm.trans
    ((Pseudofunctor.StrongTrans.pointwiseEquivalence_congr E.hom F.hom
      (fun a => Bicategory.Equivalence.appEquiv E a)
      (fun a => Bicategory.Equivalence.appEquiv F a) hHom (funext hPoint)
      (fun _ => rfl) (fun _ => rfl)).trans
        (Pseudofunctor.StrongTrans.pointwiseEquivalence_appEquiv F))

/-- The same complete-field reconstruction holds at freely supplied equal PF boundaries. -/
theorem Bicategory.Equivalence.heq_of_hom_appEquiv {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ B}
    (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₀ Q₀) (F : Bicategory.Equivalence P₁ Q₁)
    (hHom : HEq E.hom F.hom)
    (hPoint : ∀ a, HEq (Bicategory.Equivalence.appEquiv E a)
      (Bicategory.Equivalence.appEquiv F a)) :
    HEq E F := by
  cases hP
  cases hQ
  exact heq_of_eq (Bicategory.Equivalence.eq_of_hom_appEquiv E F (eq_of_heq hHom)
    (fun a => eq_of_heq (hPoint a)))

/-- Complete chosen inverse and actual point adjunctions also determine
the entire given equivalence. -/
theorem Bicategory.Equivalence.heq_of_inv_appEquiv {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ B}
    (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₀ Q₀) (F : Bicategory.Equivalence P₁ Q₁)
    (hInv : HEq E.inv F.inv)
    (hPoint : ∀ a, HEq (Bicategory.Equivalence.appEquiv E a)
      (Bicategory.Equivalence.appEquiv F a)) :
    HEq E F := by
  cases hP
  cases hQ
  have hSymm := Bicategory.Equivalence.eq_of_hom_appEquiv E.symm F.symm (eq_of_heq hInv)
    (fun a => congrArg Bicategory.Equivalence.symm (eq_of_heq (hPoint a)))
  have h := congrArg (fun K : Bicategory.Equivalence Q₀ P₀ => K.symm) hSymm
  have hE : E.symm.symm = E :=
    Bicategory.Equivalence.eq_of_fields _ _ rfl rfl HEq.rfl HEq.rfl
  have hF : F.symm.symm = F :=
    Bicategory.Equivalence.eq_of_fields _ _ rfl rfl HEq.rfl HEq.rfl
  exact heq_of_eq (hE.symm.trans (h.trans hF))

end CategoryTheory
