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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CopyHom
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.AppWhiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportIso
public import MathlibExt.CategoryTheory.Bicategory.Pasting.CompositorUnit

/-!
# The full comparison with a copied hom pseudofunctor

The hom-object replacement comes with a strong transformation having identity
object components. Its naturality is the chosen hom comparison dressed by
actual right and inverse left unitors. All three strong-transformation laws
are proved from the original copied constraints.

The existing pointwise-equivalence construction assembles the canonical
identity component adjoint equivalences into a genuine pseudofunctor adjoint
equivalence, retaining its full inverse and unit/counit modifications.

For specified Hom functors, the same comparison is rebased to the literal
functor data. Both identity components and the original unit/counit caps
are retained, and an existing comparison composes back with its original
object components.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  (F : A ⥤ᵖ B)
  (m : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (φ : ∀ {a b : A} (f : a ⟶ b), m f ≅ F.map f)

/-- The complete strong transformation from the original pseudofunctor to the
specified copied hom values, with literal identity object components. -/
noncomputable def copyHomStrongTrans : F ⟶ copyHom F m φ where
  app a := 𝟙 (F.obj a)
  naturality f :=
    ρ_ (F.map f) ≪≫ (φ f).symm ≪≫ (λ_ (m f)).symm
  naturality_naturality {a b} {f g} η := by
    change (F.map₂ η ▷ 𝟙 (F.obj b)) ≫
        ((ρ_ (F.map g)).hom ≫ (φ g).inv ≫ (λ_ (m g)).inv) =
      ((ρ_ (F.map f)).hom ≫ (φ f).inv ≫ (λ_ (m f)).inv) ≫
        (𝟙 (F.obj a) ◁ ((φ f).hom ≫ F.map₂ η ≫ (φ g).inv))
    simp only [Category.assoc]
    rw [Bicategory.rightUnitor_naturality_assoc]
    rw [← Bicategory.leftUnitor_inv_naturality]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  naturality_id a := by
    change ((ρ_ (F.map (𝟙 a))).hom ≫ (φ (𝟙 a)).inv ≫
        (λ_ (m (𝟙 a))).inv) ≫
        (𝟙 (F.obj a) ◁ ((φ (𝟙 a)).hom ≫ (F.mapId a).hom)) =
      ((F.mapId a).hom ▷ 𝟙 (F.obj a)) ≫
        (λ_ (𝟙 (F.obj a))).hom ≫ (ρ_ (𝟙 (F.obj a))).inv
    rw [Bicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← Bicategory.leftUnitor_inv_naturality_assoc]
    simp only [Iso.inv_hom_id_assoc]
    have h := (StrongTrans.id F).naturality_id a
    simpa only [StrongTrans.id, Iso.trans_hom, Iso.symm_hom,
      Category.assoc] using h
  naturality_comp {a b c} f g := by
    change
      ((ρ_ (F.map (f ≫ g))).hom ≫ (φ (f ≫ g)).inv ≫
          (λ_ (m (f ≫ g))).inv) ≫
        (𝟙 (F.obj a) ◁ ((φ (f ≫ g)).hom ≫ (F.mapComp f g).hom ≫
          ((φ f).inv ▷ F.map g) ≫ (m f ◁ (φ g).inv))) =
      ((F.mapComp f g).hom ▷ 𝟙 (F.obj c)) ≫
        (α_ (F.map f) (F.map g) (𝟙 (F.obj c))).hom ≫
        (F.map f ◁ ((ρ_ (F.map g)).hom ≫ (φ g).inv ≫ (λ_ (m g)).inv)) ≫
        (α_ (F.map f) (𝟙 (F.obj b)) (m g)).inv ≫
        (((ρ_ (F.map f)).hom ≫ (φ f).inv ≫ (λ_ (m f)).inv) ▷ m g) ≫
        (α_ (𝟙 (F.obj a)) (m f) (m g)).hom
    simp only [Category.assoc]
    rw [← Bicategory.leftUnitor_inv_naturality]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h := copyHom_compositor_unit_word (φ f) (φ g) (F.mapComp f g)
    simpa only [Category.assoc] using h.symm

/-- Exact identity component readback. -/
@[simp] theorem copyHomStrongTrans_app (a : A) :
    (copyHomStrongTrans F m φ).app a = 𝟙 (F.obj a) := rfl

/-- The naturality comparison retains the chosen iso and both genuine weak unitors. -/
@[simp] theorem copyHomStrongTrans_naturality {a b : A} (f : a ⟶ b) :
    (copyHomStrongTrans F m φ).naturality f =
      ρ_ (F.map f) ≪≫ (φ f).symm ≪≫ (λ_ (m f)).symm := rfl

/-- The actual adjoint equivalence with the copied pseudofunctor. The pointwise
inverse, unit and counit are the canonical identity-component choices. -/
noncomputable def copyHomEquivalence : Bicategory.Equivalence F (copyHom F m φ) :=
  StrongTrans.pointwiseEquivalence
    (copyHomStrongTrans F m φ)
    (fun a => Bicategory.Equivalence.id (F.obj a))
    (fun _ => rfl)

/-- The assembled equivalence keeps the specified complete forward comparison. -/
@[simp] theorem copyHomEquivalence_hom :
    (copyHomEquivalence F m φ).hom = copyHomStrongTrans F m φ := rfl

/-- The forward object components are literally identities. -/
@[simp] theorem copyHomEquivalence_hom_app (a : A) :
    (copyHomEquivalence F m φ).hom.app a = 𝟙 (F.obj a) := rfl

/-- The chosen inverse object components are the canonical identity components too. -/
@[simp] theorem copyHomEquivalence_inv_app (a : A) :
    (copyHomEquivalence F m φ).inv.app a = 𝟙 (F.obj a) := rfl

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.copyHomStrongTrans
#print axioms CategoryTheory.Pseudofunctor.copyHomEquivalence

noncomputable section

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C)
  (H : ∀ a b : B, (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b))
  (A : ∀ a b : B, H a b ≅ F.toPrelaxFunctor.mapFunctor a b)

open scoped Pseudofunctor.StrongTrans

/-- Canonical CopyHom equivalence rebased only along its exact-H identity. -/
def homComparisonTransportCanonicalEquivalence : copyHomOfHomFunctors F H A ≌ F :=
  Bicategory.Equivalence.rebase (copyHomOfHomFunctors_eq_copyHom F H A) rfl
    (copyHomEquivalence F (fun {a b} f => (H a b).obj f)
      (fun {a b} f => (A a b).app f)).symm

/-- The canonical reverse comparison has its original identity components. -/
theorem homComparisonTransportCanonicalEquivalence_hom_app (a : B) :
    (homComparisonTransportCanonicalEquivalence F H A).hom.app a = 𝟙 (F.obj a) := by
  exact rebase_hom_app (copyHomOfHomFunctors_eq_copyHom F H A) rfl
    (copyHomEquivalence F (fun {a b} f => (H a b).obj f)
      (fun {a b} f => (A a b).app f)).symm a (𝟙 (F.obj a))
    (heq_of_eq (copyHomEquivalence_inv_app F
      (fun {a b} f => (H a b).obj f) (fun {a b} f => (A a b).app f) a).symm)

/-- The canonical forward comparison has the same identity components. -/
theorem homComparisonTransportCanonicalEquivalence_inv_app (a : B) :
    (homComparisonTransportCanonicalEquivalence F H A).inv.app a = 𝟙 (F.obj a) := by
  exact rebase_inv_app (copyHomOfHomFunctors_eq_copyHom F H A) rfl
    (copyHomEquivalence F (fun {a b} f => (H a b).obj f)
      (fun {a b} f => (A a b).app f)).symm a (𝟙 (F.obj a))
    (heq_of_eq (copyHomEquivalence_hom_app F
      (fun {a b} f => (H a b).obj f) (fun {a b} f => (A a b).app f) a).symm)

/-- Standard component transport retains literal identity arrows in the
canonical reverse comparison; no new transformation laws are constructed. -/
def homComparisonTransportStrongTrans : copyHomOfHomFunctors F H A ⟶ F :=
  StrongTrans.componentTransport (homComparisonTransportCanonicalEquivalence F H A).hom
    (fun a => 𝟙 (F.obj a))
    (fun a => (eqToIso (homComparisonTransportCanonicalEquivalence_hom_app F H A a)).symm)

/-- The forward canonical comparison retains its literal identity arrows. -/
def homComparisonTransportInverseStrongTrans : F ⟶ copyHomOfHomFunctors F H A :=
  StrongTrans.componentTransport (homComparisonTransportCanonicalEquivalence F H A).inv
    (fun a => 𝟙 (F.obj a))
    (fun a => (eqToIso (homComparisonTransportCanonicalEquivalence_inv_app F H A a)).symm)

/-- Reuse the canonical adjoint equivalence and standard one-cell Iso
transport to pin both complete comparison transformations. -/
def homComparisonTransportEquivalence : copyHomOfHomFunctors F H A ≌ F :=
  let E := homComparisonTransportCanonicalEquivalence F H A
  let Ih := StrongTrans.componentTransportIso E.hom
    (fun a => 𝟙 (F.obj a))
    (fun a => (eqToIso (homComparisonTransportCanonicalEquivalence_hom_app F H A a)).symm)
  let Ii := StrongTrans.componentTransportIso E.inv
    (fun a => 𝟙 (F.obj a))
    (fun a => (eqToIso (homComparisonTransportCanonicalEquivalence_inv_app F H A a)).symm)
  ((E.changeInv Ii).symm.changeInv Ih).symm

/-- The first actual canonical comparison cap retains its native direction. -/
def homComparisonTransportUnitModificationIso :
    𝟙 (copyHomOfHomFunctors F H A) ≅
      homComparisonTransportStrongTrans F H A ≫ homComparisonTransportInverseStrongTrans F H A :=
  (homComparisonTransportEquivalence F H A).unit

/-- The separate canonical inverse cap retains the opposite native direction. -/
def homComparisonTransportCounitModificationIso :
    homComparisonTransportInverseStrongTrans F H A ≫ homComparisonTransportStrongTrans F H A ≅ 𝟙 F :=
  (homComparisonTransportEquivalence F H A).counit

private theorem rebaseUnitModIsoApp_heq {P₀ P₁ Q₀ Q₁ : B ⥤ᵖ C}
    (hp : P₀ = P₁) (hq : Q₀ = Q₁) (E : P₁ ≌ Q₁) (a : B) :
    HEq (modIsoApp (Bicategory.Equivalence.rebase hp hq E).unit a)
      (modIsoApp E.unit a) := by
  cases hp
  cases hq
  rfl

private theorem rebaseCounitModIsoApp_heq {P₀ P₁ Q₀ Q₁ : B ⥤ᵖ C}
    (hp : P₀ = P₁) (hq : Q₀ = Q₁) (E : P₁ ≌ Q₁) (a : B) :
    HEq (modIsoApp (Bicategory.Equivalence.rebase hp hq E).counit a)
      (modIsoApp E.counit a) := by
  cases hp
  cases hq
  rfl

private theorem pinIdentityUnitIso {X : C} {h i : X ⟶ X}
    (hh : h = 𝟙 X) (hi : i = 𝟙 X) (U : 𝟙 X ≅ h ≫ i)
    (hU : HEq U (ρ_ (𝟙 X)).symm) :
    U ≪≫ whiskerLeftIso h (eqToIso hi) ≪≫
        whiskerRightIso (eqToIso hh) (𝟙 X) = (ρ_ (𝟙 X)).symm := by
  cases hh
  cases hi
  cases eq_of_heq hU
  apply Iso.ext
  simp only [eqToIso_refl, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]

private theorem pinIdentityCounitIso {X : C} {h i : X ⟶ X}
    (hh : h = 𝟙 X) (hi : i = 𝟙 X) (V : i ≫ h ≅ 𝟙 X)
    (hV : HEq V (ρ_ (𝟙 X))) :
    whiskerLeftIso (𝟙 X) (eqToIso hh).symm ≪≫
        whiskerRightIso (eqToIso hi).symm h ≪≫ V = ρ_ (𝟙 X) := by
  cases hh
  cases hi
  cases eq_of_heq hV
  apply Iso.ext
  simp only [eqToIso_refl, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]

private theorem eqToIso_self_eq_refl
    {D : Type u₂} [Category.{w₂} D] {X : D} (e : X = X) : eqToIso e = Iso.refl X := by
  cases e
  rfl

private theorem eqToIso_self_trans_symm
    {D : Type u₂} [Category.{w₂} D] {X Y : D} (e : X = X) (I : X ≅ Y) :
    (eqToIso e ≪≫ I).symm = I.symm := by
  cases e
  simp only [eqToIso_refl, Iso.refl_trans]

private theorem symm_trans_eqToIso_self_symm
    {D : Type u₂} [Category.{w₂} D] {X Y : D} (I : X ≅ Y) (e : X = X) :
    (I.symm ≪≫ eqToIso e).symm = I := by
  cases e
  simp only [eqToIso_refl, Iso.trans_refl, Iso.symm_symm_eq]

private theorem homComparisonTransportUnitModificationIso_app (a : B) :
    modIsoApp (homComparisonTransportUnitModificationIso F H A) a =
      (ρ_ (𝟙 (F.obj a))).symm := by
  dsimp only [copyHomOfHomFunctors, PrelaxFunctor.mkOfHomFunctors]
  let E := homComparisonTransportCanonicalEquivalence F H A
  let h := E.hom.app a
  let i := E.inv.app a
  let hh : h = 𝟙 (F.obj a) := homComparisonTransportCanonicalEquivalence_hom_app F H A a
  let hi : i = 𝟙 (F.obj a) := homComparisonTransportCanonicalEquivalence_inv_app F H A a
  let U := modIsoApp E.unit a
  let Ec := copyHomEquivalence F (fun {a b} f => (H a b).obj f)
    (fun {a b} f => (A a b).app f)
  have raw : modIsoApp Ec.symm.unit a = (ρ_ (𝟙 (F.obj a))).symm := by
    change (StrongTrans.pointwiseInverseCounitAppIso
      (copyHomStrongTrans F (fun {a b} f => (H a b).obj f)
        (fun {a b} f => (A a b).app f))
      (fun a => Bicategory.Equivalence.id (F.obj a)) (fun _ => rfl) a).symm = _
    dsimp only [StrongTrans.pointwiseInverseCounitAppIso, Bicategory.Equivalence.id]
    exact eqToIso_self_trans_symm _ (ρ_ (𝟙 (F.obj a)))
  have hU : HEq U (ρ_ (𝟙 (F.obj a))).symm :=
    (rebaseUnitModIsoApp_heq (copyHomOfHomFunctors_eq_copyHom F H A) rfl Ec.symm a).trans
      (heq_of_eq raw)
  have project : modIsoApp (homComparisonTransportUnitModificationIso F H A) a =
      U ≪≫ whiskerLeftIso h (eqToIso hi) ≪≫
        whiskerRightIso (eqToIso hh) (𝟙 (F.obj a)) := by
    apply Iso.ext
    change (U.hom ≫ h ◁ (eqToIso hi).hom) ≫ (eqToIso hh).hom ▷ 𝟙 (F.obj a) = _
    dsimp only [copyHomOfHomFunctors, PrelaxFunctor.mkOfHomFunctors,
      PrelaxFunctor.mapFunctor, Iso.trans, whiskerLeftIso, whiskerRightIso]
    exact Category.assoc _ _ _
  exact project.trans (pinIdentityUnitIso hh hi U hU)

private theorem homComparisonTransportCounitModificationIso_app (a : B) :
    modIsoApp (homComparisonTransportCounitModificationIso F H A) a =
      ρ_ (𝟙 (F.obj a)) := by
  dsimp only [copyHomOfHomFunctors, PrelaxFunctor.mkOfHomFunctors]
  let E := homComparisonTransportCanonicalEquivalence F H A
  let h := E.hom.app a
  let i := E.inv.app a
  let hh : h = 𝟙 (F.obj a) := homComparisonTransportCanonicalEquivalence_hom_app F H A a
  let hi : i = 𝟙 (F.obj a) := homComparisonTransportCanonicalEquivalence_inv_app F H A a
  let V := modIsoApp E.counit a
  let Ec := copyHomEquivalence F (fun {a b} f => (H a b).obj f)
    (fun {a b} f => (A a b).app f)
  have raw : modIsoApp Ec.symm.counit a = ρ_ (𝟙 (F.obj a)) := by
    change (StrongTrans.pointwiseInverseUnitAppIso
      (copyHomStrongTrans F (fun {a b} f => (H a b).obj f)
        (fun {a b} f => (A a b).app f))
      (fun a => Bicategory.Equivalence.id (F.obj a)) (fun _ => rfl) a).symm = _
    dsimp only [StrongTrans.pointwiseInverseUnitAppIso, Bicategory.Equivalence.id]
    exact symm_trans_eqToIso_self_symm (ρ_ (𝟙 (F.obj a))) _
  have hV : HEq V (ρ_ (𝟙 (F.obj a))) :=
    (rebaseCounitModIsoApp_heq (copyHomOfHomFunctors_eq_copyHom F H A) rfl Ec.symm a).trans
      (heq_of_eq raw)
  have project : modIsoApp (homComparisonTransportCounitModificationIso F H A) a =
      whiskerLeftIso (𝟙 (F.obj a)) (eqToIso hh).symm ≪≫
        whiskerRightIso (eqToIso hi).symm h ≪≫ V := by
    apply Iso.ext
    change (𝟙 (F.obj a) ◁ (eqToIso hh).inv) ≫ (eqToIso hi).inv ▷ h ≫ V.hom = _
    dsimp only [Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  exact project.trans (pinIdentityCounitIso hh hi V hV)

/-- Canonical point caps retain the original inverse identity left unitor. -/
theorem homComparisonTransportUnitModificationIso_hom_app (a : B) :
    (homComparisonTransportUnitModificationIso F H A).hom.as.app a =
      (λ_ (𝟙 (F.obj a))).inv := by
  have h := congrArg Iso.hom (homComparisonTransportUnitModificationIso_app F H A a)
  simpa only [modIsoApp, Iso.symm_hom, Bicategory.unitors_inv_equal] using h

/-- The other direction retains the same original identity unitor hom. -/
theorem homComparisonTransportUnitModificationIso_inv_app (a : B) :
    (homComparisonTransportUnitModificationIso F H A).inv.as.app a =
      (λ_ (𝟙 (F.obj a))).hom := by
  have h := congrArg Iso.inv (homComparisonTransportUnitModificationIso_app F H A a)
  simpa only [modIsoApp, Iso.symm_inv, Bicategory.unitors_equal] using h

/-- The canonical opposite cap retains the original identity unitor hom. -/
theorem homComparisonTransportCounitModificationIso_hom_app (a : B) :
    (homComparisonTransportCounitModificationIso F H A).hom.as.app a =
      (λ_ (𝟙 (F.obj a))).hom := by
  have h := congrArg Iso.hom (homComparisonTransportCounitModificationIso_app F H A a)
  simpa only [modIsoApp, Bicategory.unitors_equal] using h

/-- Its inverse retains the original identity left-unitor inverse. -/
theorem homComparisonTransportCounitModificationIso_inv_app (a : B) :
    (homComparisonTransportCounitModificationIso F H A).inv.as.app a =
      (λ_ (𝟙 (F.obj a))).inv := by
  have h := congrArg Iso.inv (homComparisonTransportCounitModificationIso_app F H A a)
  simpa only [modIsoApp, Bicategory.unitors_inv_equal] using h

/-- The equivalence retains the complete reverse comparison. -/
theorem homComparisonTransportEquivalence_hom :
    (homComparisonTransportEquivalence F H A).hom = homComparisonTransportStrongTrans F H A := rfl

/-- The equivalence retains the complete forward comparison. -/
theorem homComparisonTransportEquivalence_inv :
    (homComparisonTransportEquivalence F H A).inv = homComparisonTransportInverseStrongTrans F H A := rfl

/-- The actual canonical first cap is unchanged by the compatibility name. -/
theorem homComparisonTransportEquivalence_unit :
    (homComparisonTransportEquivalence F H A).unit = homComparisonTransportUnitModificationIso F H A := rfl

/-- Canonical adjoint-equivalence triangles already make counit
adjointification inert, retaining the precise original readback conclusion. -/
theorem homComparisonTransportEquivalence_counit :
    (homComparisonTransportEquivalence F H A).counit =
      Bicategory.adjointifyCounit
        (homComparisonTransportUnitModificationIso F H A)
        (homComparisonTransportCounitModificationIso F H A) := by
  let E := homComparisonTransportEquivalence F H A
  change E.counit = Bicategory.adjointifyCounit E.unit E.counit
  symm
  rw [Bicategory.adjointifyCounit, ← Bicategory.leftZigzagIso_symm, E.left_triangle]
  apply Iso.ext
  simp

/-- Compose the original Q comparison with the canonical forward transport,
then use the existing component change to retain every original Q arrow. -/
def homComparisonTransportBackStrongTrans (Q : B ⥤ᵖ C) (Γ : Q ⟶ F) :
    Q ⟶ copyHomOfHomFunctors F H A :=
  StrongTrans.componentTransport
    (Γ ≫ homComparisonTransportInverseStrongTrans F H A)
    (fun a => Γ.app a) (fun a => (ρ_ (Γ.app a)).symm)

/-- Every old Q component remains literally unchanged. -/
theorem homComparisonTransportBackStrongTrans_app (Q : B ⥤ᵖ C) (Γ : Q ⟶ F) (a : B) :
    (homComparisonTransportBackStrongTrans F H A Q Γ).app a = Γ.app a := rfl

/-- The existing component modification retains the full chronological
comparison back to the exact H structure, while Q constraints stay separate. -/
def homComparisonTransportBackModificationIso (Q : B ⥤ᵖ C) (Γ : Q ⟶ F) :
    Γ ≫ homComparisonTransportInverseStrongTrans F H A ≅ homComparisonTransportBackStrongTrans F H A Q Γ :=
  (StrongTrans.componentTransportIso
    (Γ ≫ homComparisonTransportInverseStrongTrans F H A)
    (fun a => Γ.app a) (fun a => (ρ_ (Γ.app a)).symm)).symm

end CategoryTheory.Pseudofunctor

end
