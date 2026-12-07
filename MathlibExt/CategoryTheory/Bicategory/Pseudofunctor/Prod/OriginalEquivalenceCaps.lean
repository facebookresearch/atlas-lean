/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.UnitSquare
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations

/-!
# Original caps of the existing product-equivalence factory

The existing equivProdMap factory is reused unchanged. Actual pointwise
adjunction triangles show that its counit adjointification preserves the
original product counit. The original component units and counits give the
inverse-naturality unit square, so the whole selected inverse transformation
is the original native product inverse. No product factory or inverse
hierarchy is recreated, and no cap compatibility is supplied as a law.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.OriginalEquivalenceCaps

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wN vN uN wA wB wC wD vA vB vC vD uA uB uC uD

/-- A real left triangle makes the original counit fixed by native adjointification. -/
private theorem adjointifyCounit_preservesCaps {N : Type uN} [Bicategory.{wN, vN} N]
    {a b : N} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b)
    (h : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm) :
    adjointifyCounit η ε = ε := by
  dsimp only [adjointifyCounit]
  rw [← leftZigzagIso_symm, h]
  apply Iso.ext
  dsimp only [Iso.trans, Iso.symm, Bicategory.whiskerLeftIso]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- Forward-only reindexing retains the original whole unit through its actual path. -/
private theorem unit_forwardTransport {N : Type uN} [Bicategory.{wN, vN} N]
    {a b : N} (E : a ≌ b) (l : a ⟶ b) (h : E.hom = l) :
    HEq (E.unit ≪≫ eqToIso (congrArg (fun z => z ≫ E.inv) h)) E.unit := by
  cases h
  simp only [eqToIso_refl, Iso.trans_refl]
  exact HEq.rfl

/-- Forward-only reindexing retains the original whole counit through its actual path. -/
private theorem counit_forwardTransport {N : Type uN} [Bicategory.{wN, vN} N]
    {a b : N} (E : a ≌ b) (l : a ⟶ b) (h : E.hom = l) :
    HEq ((eqToIso (congrArg (fun z => E.inv ≫ z) h)).symm ≪≫ E.counit) E.counit := by
  cases h
  rw [eqToIso_refl]
  have hRefl : (Iso.refl (E.inv ≫ E.hom)).symm = Iso.refl (E.inv ≫ E.hom) := rfl
  rw [hRefl, Iso.refl_trans]

/-- Reindex the SAME original naturality Iso through a free family of forward edges.
Only the free family is eliminated; actual pointwise equivalence records and caps are retained. -/
private theorem iso_endpointTransport
    {A : Type uA} [Bicategory.{wA, vA} A]
    {B : Type uB} [Bicategory.{wB, vB} B] {P Q : A ⥤ᵖ B}
    (α : P ⟶ Q) (l : ∀ a, P.obj a ⟶ Q.obj a) (hl : l = α.app)
    {a b : A} (f : a ⟶ b) :
    HEq
      (eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun hl b)) ≪≫
        α.naturality f ≪≫
        (eqToIso (congrArg (fun z => z ≫ Q.map f) (congrFun hl a))).symm)
      (α.naturality f) := by
  subst l
  change HEq
    (Iso.refl (P.map f ≫ α.app b) ≪≫
      (α.naturality f ≪≫ Iso.refl (α.app a ≫ Q.map f)))
    (α.naturality f)
  simpa only [Iso.refl_trans, Iso.trans_refl] using
    (HEq.rfl : HEq (α.naturality f) (α.naturality f))

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F₀ F₁ : A ⥤ᵖ B} {G₀ G₁ : C ⥤ᵖ D}

noncomputable section

/-- The exact pointwise input already used inside equivProdMap, not a new factory. -/
private def point (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (prodMap F₀ G₀).obj X ≌ (prodMap F₁ G₁).obj X :=
  ((Bicategory.Equivalence.appEquiv e X.1).toSpecified.prod
    (Bicategory.Equivalence.appEquiv k X.2).toSpecified).adjointify

/-- The existing pointwise factory already retains the original paired unit. -/
private theorem point_unit (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (point e k X).unit =
      (Bicategory.Equivalence.appEquiv e X.1).unit.prod
        (Bicategory.Equivalence.appEquiv k X.2).unit := rfl

/-- Product of the two actual adjunction triangles retains the original paired counit. -/
private theorem point_counit (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (point e k X).counit =
      (Bicategory.Equivalence.appEquiv e X.1).counit.prod
        (Bicategory.Equivalence.appEquiv k X.2).counit := by
  let E := Bicategory.Equivalence.appEquiv e X.1
  let K := Bicategory.Equivalence.appEquiv k X.2
  let f : (prodMap F₀ G₀).obj X ⟶ (prodMap F₁ G₁).obj X := (E.hom, K.hom)
  let g : (prodMap F₁ G₁).obj X ⟶ (prodMap F₀ G₀).obj X := (E.inv, K.inv)
  let U : 𝟙 ((prodMap F₀ G₀).obj X) ≅ f ≫ g := E.unit.prod K.unit
  let V : g ≫ f ≅ 𝟙 ((prodMap F₁ G₁).obj X) := E.counit.prod K.counit
  let adj : f ⊣ g := Bicategory.Adjunction.prodAdj E.toAdjunction K.toAdjunction
  have hTriangle : leftZigzagIso U V = λ_ f ≪≫ (ρ_ f).symm := by
    apply Iso.ext
    change leftZigzag adj.unit adj.counit = (λ_ f).hom ≫ (ρ_ f).inv
    exact adj.left_triangle
  change adjointifyCounit U V = V
  exact adjointifyCounit_preservesCaps U V hTriangle

/-- The original inverse one-cell of each supplied pointwise equivalence is retained. -/
theorem equivProdMap_inv_app (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (equivProdMap e k).inv.app X = (e.inv.app X.1, k.inv.app X.2) := rfl

/-- The entire original paired unit Iso is retained at every point. -/
theorem equivProdMap_unit_app (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    modIsoApp (equivProdMap e k).unit X =
      (modIsoApp e.unit X.1).prod (modIsoApp k.unit X.2) := by
  let P := prodMap F₀ G₀
  let Q := prodMap F₁ G₁
  let α : P ⟶ Q := StrongTrans.prod e.hom k.hom
  let points : ∀ X, P.obj X ≌ Q.obj X := point e k
  let he : ∀ X, (points X).hom = α.app X := fun _ => rfl
  let path := congrArg (fun z => z ≫ (points X).inv) (he X)
  have hTransport : HEq ((points X).unit ≪≫ eqToIso path) (points X).unit :=
    unit_forwardTransport (points X) (α.app X) (he X)
  have hPoint : (points X).unit =
      (modIsoApp e.unit X.1).prod (modIsoApp k.unit X.2) := point_unit e k X
  apply Iso.ext
  change ((points X).unit ≪≫ eqToIso path).hom = _
  exact congrArg Iso.hom ((eq_of_heq hTransport).trans hPoint)

/-- The entire original paired counit Iso follows from the original actual triangles. -/
theorem equivProdMap_counit_app (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    modIsoApp (equivProdMap e k).counit X =
      (modIsoApp e.counit X.1).prod (modIsoApp k.counit X.2) := by
  let P := prodMap F₀ G₀
  let Q := prodMap F₁ G₁
  let α : P ⟶ Q := StrongTrans.prod e.hom k.hom
  let points : ∀ X, P.obj X ≌ Q.obj X := point e k
  let he : ∀ X, (points X).hom = α.app X := fun _ => rfl
  let path := congrArg (fun z => (points X).inv ≫ z) (he X)
  have hTransport : HEq ((eqToIso path).symm ≪≫ (points X).counit) (points X).counit :=
    counit_forwardTransport (points X) (α.app X) (he X)
  have hPoint : (points X).counit =
      (modIsoApp e.counit X.1).prod (modIsoApp k.counit X.2) := point_counit e k X
  apply Iso.ext
  change ((eqToIso path).symm ≪≫ (points X).counit).hom = _
  exact congrArg Iso.hom ((eq_of_heq hTransport).trans hPoint)

/-- Native inverse naturality is the original pair, by its actual unit modification squares. -/
theorem equivProdMap_inverseNaturality (e : F₀ ≌ F₁) (k : G₀ ≌ G₁)
    {X Y : A × C} (f : X ⟶ Y) :
    (equivProdMap e k).inv.naturality f =
      (e.inv.naturality f.1).prod (k.inv.naturality f.2) := by
  let P : (A × C) ⥤ᵖ (B × D) := prodMap F₀ G₀
  let Q : (A × C) ⥤ᵖ (B × D) := prodMap F₁ G₁
  let α : P ⟶ Q := StrongTrans.prod e.hom k.hom
  let points : ∀ Z, P.obj Z ≌ Q.obj Z := point e k
  let he : ∀ Z, (points Z).hom = α.app Z := fun _ => rfl
  let hl : (fun Z => (points Z).hom) = α.app := funext he
  let N : P.map f ≫ α.app Y ≅ α.app X ≫ Q.map f := α.naturality f
  have hReceiver : N = α.naturality f := rfl
  have hForward : HEq
      (StrongTrans.pointwiseForwardNaturalityIso α points he f) N := by
    rw [hReceiver]
    exact iso_endpointTransport (P := P) (Q := Q) α
      (fun Z => (points Z).hom) hl f
  let R : Q.map f ≫ (points Y).inv ≅ (points X).inv ≫ P.map f :=
    (e.inv.naturality f.1).prod (k.inv.naturality f.2)
  have hUnitSquare :
      (prodMap F₀ G₀).map f ◁ (point e k Y).toAdjunction.unit ≫
          (α_ _ _ _).inv ≫ N.hom ▷ (point e k Y).inv ≫ (α_ _ _ _).hom ≫
          (point e k X).hom ◁ R.hom ≫ (α_ _ _ _).inv =
        (ρ_ ((prodMap F₀ G₀).map f)).hom ≫
          (λ_ ((prodMap F₀ G₀).map f)).inv ≫
            (point e k X).toAdjunction.unit ▷ (prodMap F₀ G₀).map f := by
    apply Prod.ext
    · exact Bicategory.Equivalence.appEquiv_unitSquare e f.1
    · exact Bicategory.Equivalence.appEquiv_unitSquare k f.2
  have hR := Bicategory.mateEquiv_eq_inv_of_unit_square
    (point e k X).toAdjunction (point e k Y).toAdjunction N.hom R hUnitSquare
  apply Iso.ext_inv
  change (StrongTrans.pointwiseInverseNaturalityIso α
    (point e k) (fun _ => rfl) f).inv = R.inv
  calc
    _ = mateEquiv (point e k X).toAdjunction (point e k Y).toAdjunction
        (StrongTrans.pointwiseForwardNaturalityIso α (point e k) (fun _ => rfl) f).hom :=
      StrongTrans.pointwiseInverseNaturalityIso_inv α (point e k) (fun _ => rfl) f
    _ = mateEquiv (point e k X).toAdjunction (point e k Y).toAdjunction N.hom := by
      have hMappedForward :
          (StrongTrans.pointwiseForwardNaturalityIso α points he f).hom = N.hom :=
        congrArg Iso.hom (eq_of_heq hForward)
      exact congrArg
        (mateEquiv (point e k X).toAdjunction (point e k Y).toAdjunction)
        hMappedForward
    _ = R.inv := hR

/-- The entire original chosen inverse transformation is retained, not just its components. -/
theorem equivProdMap_inv (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) :
    (equivProdMap e k).inv = StrongTrans.prod e.inv k.inv := by
  apply StrongTrans.ext
  · intro X
    rfl
  · intro X Y f
    exact heq_of_eq (equivProdMap_inverseNaturality e k f)

/-- The original unit hom map is retained separately at every point. -/
theorem equivProdMap_unit_hom_app (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (equivProdMap e k).unit.hom.as.app X =
      (e.unit.hom.as.app X.1, k.unit.hom.as.app X.2) :=
  congrArg Iso.hom (equivProdMap_unit_app e k X)

/-- The original unit inv map is retained separately at every point. -/
theorem equivProdMap_unit_inv_app (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (equivProdMap e k).unit.inv.as.app X =
      (e.unit.inv.as.app X.1, k.unit.inv.as.app X.2) :=
  congrArg Iso.inv (equivProdMap_unit_app e k X)

/-- The original counit hom map is retained separately at every point. -/
theorem equivProdMap_counit_hom_app (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (equivProdMap e k).counit.hom.as.app X =
      (e.counit.hom.as.app X.1, k.counit.hom.as.app X.2) :=
  congrArg Iso.hom (equivProdMap_counit_app e k X)

/-- The original counit inv map is retained separately at every point. -/
theorem equivProdMap_counit_inv_app (e : F₀ ≌ F₁) (k : G₀ ≌ G₁) (X : A × C) :
    (equivProdMap e k).counit.inv.as.app X =
      (e.counit.inv.as.app X.1, k.counit.inv.as.app X.2) :=
  congrArg Iso.inv (equivProdMap_counit_app e k X)

end

end CategoryTheory.Pseudofunctor.OriginalEquivalenceCaps
