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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Unit
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.InverseNaturality

/-!
# Full right-unit naturality for pseudofunctors

The right-first horizontal composite with identity is compared by a full
modification Iso with right whiskering by the actual identity pseudofunctor.
Endpoint transport supplies the forward square; the inverse square retains
the actual compCompIdEquiv units and adjusted counits. The component retains
weak unitors. Source and target bicategories have six independent universe
levels. No outer Bicat StrongTrans or Data instance is asserted here.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]

/-- The full right-unit square uses the original forward unit comparisons. -/
def rightUnitNaturalityIso {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (hcomp η (𝟙 (@Pseudofunctor.id B instB)) ≫ compCompIdHom G) ≅
      (compCompIdHom F ≫ η) := by
  let I : B ⥤ᵖ B := @Pseudofunctor.id B instB
  let H : F.comp I ⟶ G.comp I := pfWhiskerRight η I
  have hH : HEq H η := by
    apply StrongTrans.st_hext (comp_id' F) (comp_id' G) HEq.rfl
    apply heq_of_eq
    funext a b f
    change
      (Iso.refl (F.map f ≫ η.app b) ≪≫ η.naturality f ≪≫
          Iso.refl (η.app a ≫ G.map f)) = η.naturality f
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  let core : hcomp η (𝟙 I) ≅ H := by
    change H ≫ 𝟙 (G.comp I) ≅ H
    exact ρ_ H
  exact Bicategory.transportIsoOfHEq (comp_id' F) (comp_id' G)
    (compCompIdHom_eqToHom F) (compCompIdHom_eqToHom G) core hH

/--
The full inverse square retains the actual chosen right-unit equivalences,
including their adjusted counits, rather than selecting a raw pointwise inverse.
-/
def rightUnitInverseNaturalityIso {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (η ≫ compCompIdInv G) ≅
      (compCompIdInv F ≫ hcomp η (𝟙 (@Pseudofunctor.id B instB))) :=
  Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    (compCompIdEquiv F).toSpecified (compCompIdEquiv G).toSpecified
    (hcomp η (𝟙 (@Pseudofunctor.id B instB))) η (rightUnitNaturalityIso η)

/--
The hom component of the actual full right-unit naturality ModIso.
The endpoint transport, core right unitor, and inverse left unitor are
projected separately in the original target hom category. No given
component formula or Bicat Data equality is used.
-/
theorem rightUnitNaturalityIso_hom_app {F G : A ⥤ᵖ B}
    (η : F ⟶ G) (a : A) :
    HEq
      (let I : B ⥤ᵖ B := @Pseudofunctor.id B instB
       let K0 : A ⥤ᵖ B := F.comp I
       let K1 : A ⥤ᵖ B := G
       let s0 : @StrongTrans A instA B instB K0 K1 :=
         @StrongTrans.vcomp A instA B instB K0 (G.comp I) K1
           (hcomp η (𝟙 I)) (compCompIdHom G)
       let s1 : @StrongTrans A instA B instB K0 K1 :=
         @StrongTrans.vcomp A instA B instB K0 F K1 (compCompIdHom F) η
       let HC : Category (@StrongTrans A instA B instB K0 K1) :=
         @StrongTrans.homCategory A instA B instB K0 K1
       @StrongTrans.Modification.app A instA B instB K0 K1 s0 s1
         (@StrongTrans.Hom.as A instA B instB K0 K1 s0 s1
           (@Iso.hom (@StrongTrans A instA B instB K0 K1) HC s0 s1
             (rightUnitNaturalityIso η))) a)
      ((ρ_ (η.app a ≫ 𝟙 (G.obj a))).hom ≫
        (ρ_ (η.app a)).hom ≫ (λ_ (η.app a)).inv) := by
  let I : B ⥤ᵖ B := @Pseudofunctor.id B instB
  let H : F.comp I ⟶ G.comp I := pfWhiskerRight η I
  have hH : HEq H η := by
    apply StrongTrans.st_hext (comp_id' F) (comp_id' G) HEq.rfl
    apply heq_of_eq
    funext b c f
    change
      (Iso.refl (F.map f ≫ η.app c) ≪≫ η.naturality f ≪≫
          Iso.refl (η.app b ≫ G.map f)) = η.naturality f
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  let core : hcomp η (𝟙 I) ≅ H := by
    change H ≫ 𝟙 (G.comp I) ≅ H
    exact ρ_ H
  have h := StrongTrans.Hom.transportIsoOfHEq_hom_app_heq
    (comp_id' F) (comp_id' G)
    (compCompIdHom_eqToHom F) (compCompIdHom_eqToHom G) core hH a
  have hPrefix :
      HEq ((ρ_ ((hcomp η (𝟙 I)).app a)).hom)
        ((ρ_ (η.app a ≫ 𝟙 (G.obj a))).hom) :=
    HEq.rfl
  have hCore :
      HEq (core.hom.as.app a) ((ρ_ (η.app a)).hom) :=
    HEq.rfl
  have hSuffix :
      HEq ((λ_ (H.app a)).inv) ((λ_ (η.app a)).inv) :=
    HEq.rfl
  have hTail := CategoryTheory.heq_comp
    (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) hCore hSuffix
  have hWord := CategoryTheory.heq_comp
    (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) hPrefix hTail
  exact h.trans hWord

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]

/-- The complete chosen inverse-unit point retains its right identity factor. -/
public theorem rightUnitInverseNaturalityIso_app
    {S S' : A ⥤ᵖ B} (eta : S ⟶ S') (a : A) :
    modIsoApp (rightUnitInverseNaturalityIso eta) a =
      (λ_ (eta.app a ≫ 𝟙 (S'.obj a))).symm := by
  let I : B ⥤ᵖ B := @Pseudofunctor.id B instB
  let p : S.comp I ⟶ S'.comp I := hcomp eta (𝟙 I)
  let x : B := S.obj a
  let y : B := S'.obj a
  let jx : x ⟶ x := 𝟙 x
  let jy : y ⟶ y := 𝟙 y
  let h : x ⟶ y := eta.app a
  let eS := compCompIdEquiv S
  let eS' := compCompIdEquiv S'
  let EX : x ≌ x := eS.appEquiv a
  let EY : y ≌ y := eS'.appEquiv a
  let n := rightUnitNaturalityIso eta
  have hXhom : EX.hom = jx := rfl
  have hXinv : EX.inv = jx := rfl
  have hYhom : EY.hom = jy := rfl
  have hYinv : EY.inv = jy := rfl
  have hUX : EX.unit = (ρ_ jx).symm := rfl
  have hUY : EY.unit = (ρ_ jy).symm := rfl
  have hp : p.app a = h ≫ jy := rfl
  -- Keep the actual adjusted counit; determine it from its genuine triangle.
  have hCX : EX.counit = ρ_ jx := by
    let eps : jx ≫ jx ≅ jx := EX.counit
    have hTriangle :
        Bicategory.leftZigzag (ρ_ jx).inv eps.hom =
          (λ_ jx).hom ≫ (ρ_ jx).inv := by
      have ht := EX.left_triangle_hom
      rw [hUX] at ht
      exact ht
    have hu : (λ_ jx).hom = (ρ_ jx).hom :=
      Bicategory.unitors_equal (a := x)
    have hPrefix :
        (ρ_ jx).inv ▷ jx ≫ (α_ jx jx jx).hom ≫
          (λ_ (jx ≫ jx)).hom = 𝟙 (jx ≫ jx) := by
      let a3 : @Iso (x ⟶ x) (@Bicategory.homCategory B instB x x)
          ((jx ≫ jx) ≫ jx) (jx ≫ (jx ≫ jx)) :=
        @Bicategory.associator B instB x x x x jx jx jx
      rw [Bicategory.leftUnitor_comp, hu]
      change (ρ_ jx).inv ▷ jx ≫ a3.hom ≫
        (a3.inv ≫ (ρ_ jx).hom ▷ jx) = 𝟙 (jx ≫ jx)
      rw [Iso.hom_inv_id_assoc a3]
      rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
        Bicategory.id_whiskerRight]
    have hImage :
        Bicategory.leftZigzag (ρ_ jx).inv eps.hom ≫ (λ_ jx).hom = eps.hom := by
      calc
        _ = ((ρ_ jx).inv ▷ jx ≫ (α_ jx jx jx).hom ≫ jx ◁ eps.hom) ≫
            (λ_ jx).hom := by
          dsimp only [Bicategory.leftZigzag]
          bicategory
        _ = ((ρ_ jx).inv ▷ jx ≫ (α_ jx jx jx).hom ≫
            (λ_ (jx ≫ jx)).hom) ≫ eps.hom := by
          simpa only [Category.assoc] using
            congrArg
              (fun m => ((ρ_ jx).inv ▷ jx ≫ (α_ jx jx jx).hom) ≫ m)
              (Bicategory.leftUnitor_naturality eps.hom)
        _ = eps.hom := by rw [hPrefix, Category.id_comp]
    apply Iso.ext
    calc
      eps.hom = Bicategory.leftZigzag (ρ_ jx).inv eps.hom ≫ (λ_ jx).hom :=
        hImage.symm
      _ = ((λ_ jx).hom ≫ (ρ_ jx).inv) ≫ (λ_ jx).hom := by rw [hTriangle]
      _ = (ρ_ jx).hom := by
        rw [hu]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Identify the entire actual forward square, not just a guessed inverse hom.
  have hForward : modIsoApp n a =
      ρ_ (h ≫ jy) ≪≫ ρ_ h ≪≫ (λ_ h).symm := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom]
    apply eq_of_heq
    have hn := @rightUnitNaturalityIso_hom_app A instA B instB S S' eta a
    exact HEq.trans (by rfl) hn
  -- Store all ORIGINAL caps at literal native one-cell indices.
  let pointX : Category (x ⟶ x) := @Bicategory.homCategory B instB x x
  let pointY : Category (y ⟶ y) := @Bicategory.homCategory B instB y y
  let pointCat : Category (x ⟶ y) := @Bicategory.homCategory B instB x y
  let UX : @Iso (x ⟶ x) pointX jx (jx ≫ jx) := EX.unit
  let CX : @Iso (x ⟶ x) pointX (jx ≫ jx) jx := EX.counit
  let UY : @Iso (y ⟶ y) pointY jy (jy ≫ jy) := EY.unit
  let CY : @Iso (y ⟶ y) pointY (jy ≫ jy) jy := EY.counit
  let SX : Bicategory.SpecifiedEquivalence x x :=
    { hom := jx, inv := jx, unit := UX, counit := CX }
  let SY : Bicategory.SpecifiedEquivalence y y :=
    { hom := jy, inv := jy, unit := UY, counit := CY }
  have hSpecX : EX.toSpecified = SX := rfl
  have hSpecY : EY.toSpecified = SY := rfl
  -- Transfer already-proved actual values only in their fixed native Iso fibers.
  have hCXNative : CX = ρ_ jx := by
    apply eq_of_heq
    exact HEq.trans (by rfl) (heq_of_eq hCX)
  have hUYNative : UY = (ρ_ jy).symm := by
    apply eq_of_heq
    exact HEq.trans (by rfl) (heq_of_eq hUY)
  let pNative : x ⟶ y := h ≫ jy
  let forwardNative : @Iso (x ⟶ y) pointCat
      (pNative ≫ jy) (jx ≫ h) := modIsoApp n a
  let actualNative : @Iso (x ⟶ y) pointCat pNative (jx ≫ pNative) :=
    modIsoApp (rightUnitInverseNaturalityIso eta) a
  let inverseNative : @Iso (x ⟶ y) pointCat pNative (jx ≫ pNative) :=
    @Bicategory.SpecifiedEquivalence.inverseNaturalityIso B instB x x y y
      SX SY pNative h forwardNative
  have hWhole : actualNative = inverseNative := by
    apply eq_of_heq
    have hComputed :=
      modIsoApp_inverseNaturalityIso_heq eS eS' p eta n a
    -- Both whole specified-record identifications are definitional.
    exact HEq.trans (by rfl) (hComputed.trans (by rfl))
  have hForwardNative : forwardNative =
      ρ_ pNative ≪≫ ρ_ h ≪≫ (λ_ h).symm :=
    hForward
  -- Only the whole identified literal records are split.
  have hNormalized : inverseNative = (λ_ pNative).symm := by
    apply Iso.ext
    dsimp only [inverseNative, SX, SY,
      Bicategory.SpecifiedEquivalence.inverseNaturalityIso,
      Bicategory.SpecifiedEquivalence.bendL, Bicategory.SpecifiedEquivalence.bendR]
    simp only [hCXNative, hUYNative, hForwardNative]
    dsimp only [bicategoricalIsoComp]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerRightIso_inv]
    dsimp only [pNative, h, jx, jy, x, y]
    bicategory
  exact hWhole.trans hNormalized

end CategoryTheory.Pseudofunctor
