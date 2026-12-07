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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Equivalence
public import MathlibExt.CategoryTheory.Tricategory.Precomposition.Equivalence
public import MathlibExt.CategoryTheory.Tricategory.Associator.Restrictions
public import MathlibExt.CategoryTheory.Tricategory.Adjunction
public import MathlibExt.CategoryTheory.Bicategory.Pasting.SevenIso

/-!
# Endpoint composition under specified internal biequivalences

The full endpoint-composition equivalence is the seven-stage paste of native
associator restrictions, composite precomposition, mapped middle cancellation,
and the left unitor. One construction supplies both the whole equivalence
and its component comparison. All chosen composition caps remain.
-/

@[expose] public section

namespace CategoryTheory.TricategoryData

open CategoryTheory Category Bicategory Pseudofunctor TricategoryStruct
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {T : Type u} [TricategoryData.{x, w, v, u} T]
  {a b c d : T}

/-- The actual fixed-first associator restriction retains the original point. -/
theorem firstAssociatorRestriction_hom_app (p : a ⟶ b) (f : b ⟶ c) (g : c ⟶ d) :
    (firstAssociatorRestriction p).hom.app (f, g) = assoc₂ p f g := by
  unfold firstAssociatorRestriction
  apply Pseudofunctor.rebase_hom_app
  exact HEq.rfl

/-- The actual fixed-middle restriction has the original associator component. -/
theorem middleAssociatorRestriction_hom_app (q : b ⟶ c) (f : a ⟶ b) (g : c ⟶ d) :
    (middleAssociatorRestriction q).hom.app (f, g) = assoc₂ f q g := by
  unfold middleAssociatorRestriction
  apply Pseudofunctor.rebase_hom_app
  exact HEq.rfl

/-- The actual fixed-last inverse is the original selected inverse associator. -/
theorem lastAssociatorRestriction_inv_app (q : c ⟶ d) (f : a ⟶ b) (g : b ⟶ c) :
    (lastAssociatorRestriction q).inv.app (f, g) = assoc₂Inv f g q := by
  unfold lastAssociatorRestriction
  apply Pseudofunctor.rebase_inv_app
  exact HEq.rfl

/-- The original precomposition comparison's actual identity point is removed
by its unitor Iso. -/
def preCompCompEquivInvAppIso (p : a ⟶ b) (q : b ⟶ c) (f : c ⟶ d) :
    (Tricategory.Precomposition.preCompCompEquiv p q).inv.app f ≅ assoc₂Inv p q f := by
  have point : (Tricategory.Precomposition.preCompCompEquiv p q).inv.app f =
      assoc₂Inv p q f ≫ 𝟙 ((p ≫ q) ≫ f) := by
    unfold Tricategory.Precomposition.preCompCompEquiv
    apply Pseudofunctor.rebase_inv_app
    exact HEq.rfl
  exact eqToIso point ≪≫ ρ_ (assoc₂Inv p q f)

variable {A B C x₀ y z : T}

/-- The first five original structural factors of the endpoint compositor. -/
def endpointCompositionPrefixWord
    (ex : SpecifiedBiequivalence A x₀) (ey : SpecifiedBiequivalence B y)
    (ez : SpecifiedBiequivalence C z) (f : x₀ ⟶ y) (g : y ⟶ z) :
    ((ex.hom ≫ f) ≫ ey.inv) ≫ ((ey.hom ≫ g) ≫ ez.inv) ⟶
      (ex.hom ≫ f) ≫ (g ≫ ez.inv) :=
  (((assoc₂ (ex.hom ≫ f) ey.inv ((ey.hom ≫ g) ≫ ez.inv) ≫
    ((ex.hom ≫ f) ◁ₜ assoc₂Inv ey.inv (ey.hom ≫ g) ez.inv)) ≫
      ((ex.hom ≫ f) ◁ₜ (assoc₂Inv ey.inv ey.hom g ▷ₜ ez.inv))) ≫
        ((ex.hom ≫ f) ◁ₜ ((ey.invHom.hom ▷ₜ g) ▷ₜ ez.inv))) ≫
          ((ex.hom ≫ f) ◁ₜ (lUnit₂ g ▷ₜ ez.inv))

/-- The original seven-stage word, with its chosen associator inverses and middle cap. -/
def endpointCompositionWord
    (ex : SpecifiedBiequivalence A x₀) (ey : SpecifiedBiequivalence B y)
    (ez : SpecifiedBiequivalence C z) (f : x₀ ⟶ y) (g : y ⟶ z) :
    ((ex.hom ≫ f) ≫ ey.inv) ≫ ((ey.hom ≫ g) ≫ ez.inv) ⟶
      (ex.hom ≫ (f ≫ g)) ≫ ez.inv :=
  (endpointCompositionPrefixWord ex ey ez f g ≫ assoc₂Inv (ex.hom ≫ f) g ez.inv) ≫
    (assoc₂ ex.hom f g ▷ₜ ez.inv)

/-- The single seven-stage construction, paired with its proved point comparison.
The equivalence projection retains all chosen `.trans` unit and counit data. -/
def endpointCompositionConstruction {A B C x₀ y z : T}
    (ex : TricategoryStruct.SpecifiedBiequivalence A x₀)
    (ey : TricategoryStruct.SpecifiedBiequivalence B y)
    (ez : TricategoryStruct.SpecifiedBiequivalence C z) :
    Σ E : Bicategory.Equivalence
      ((((preComp ex.hom y).comp (postComp A ey.inv)).prodMap
          ((preComp ey.hom z).comp (postComp B ez.inv))).comp
        (TricategoryStruct.comp' (a := A) (b := B) (c := C)))
      ((TricategoryStruct.comp' (a := x₀) (b := y) (c := z)).comp
        ((preComp ex.hom z).comp (postComp A ez.inv))),
      ∀ (f : x₀ ⟶ y) (g : y ⟶ z),
        E.hom.app (f, g) ≅ endpointCompositionWord ex ey ez f g := by
  let P : (x₀ ⟶ y) ⥤ᵖ (A ⟶ y) := preComp ex.hom y
  let D : (y ⟶ z) ⥤ᵖ (B ⟶ z) := preComp ey.hom z
  let RB : (B ⟶ z) ⥤ᵖ (B ⟶ C) := postComp B ez.inv
  let RY : (y ⟶ z) ⥤ᵖ (y ⟶ C) := postComp y ez.inv
  let CZ : (B ⟶ z) ⥤ᵖ (y ⟶ z) := preComp ey.inv z
  let CC : (B ⟶ C) ⥤ᵖ (y ⟶ C) := preComp ey.inv C
  let PA : (x₀ ⟶ z) ⥤ᵖ (A ⟶ z) := preComp ex.hom z
  let RA : (A ⟶ z) ⥤ᵖ (A ⟶ C) := postComp A ez.inv
  let Kcd : (y ⟶ z) ⥤ᵖ (y ⟶ z) := preComp (ey.inv ≫ ey.hom) z
  let Kid : (y ⟶ z) ⥤ᵖ (y ⟶ z) := preComp (𝟙 y) z
  let IAy := Pseudofunctor.id (A ⟶ y)
  let Iyz := Pseudofunctor.id (y ⟶ z)
  let IBC := Pseudofunctor.id (B ⟶ C)
  let CABC : ((A ⟶ B) × (B ⟶ C)) ⥤ᵖ (A ⟶ C) :=
    TricategoryStruct.comp'
  let CAYC : ((A ⟶ y) × (y ⟶ C)) ⥤ᵖ (A ⟶ C) :=
    TricategoryStruct.comp'
  let CAYZ : ((A ⟶ y) × (y ⟶ z)) ⥤ᵖ (A ⟶ z) :=
    TricategoryStruct.comp'
  let CXYZ : ((x₀ ⟶ y) × (y ⟶ z)) ⥤ᵖ (x₀ ⟶ z) :=
    TricategoryStruct.comp'
  let Wxy : (x₀ ⟶ y) ⥤ᵖ (A ⟶ B) :=
    P.comp (postComp A ey.inv)
  let Wyz : (y ⟶ z) ⥤ᵖ (B ⟶ C) := D.comp RB
  let Wxz : (x₀ ⟶ z) ⥤ᵖ (A ⟶ C) := PA.comp RA
  let N0 := (Wxy.prodMap Wyz).comp CABC
  let N1 := (P.prodMap ((D.comp RB).comp CC)).comp CAYC
  let N2 := (P.prodMap ((D.comp CZ).comp RY)).comp CAYC
  let N3 := (P.prodMap (Kcd.comp RY)).comp CAYC
  let N4 := (P.prodMap (Kid.comp RY)).comp CAYC
  let N5 := (P.prodMap RY).comp CAYC
  let N6 := ((P.prodMap Iyz).comp CAYZ).comp RA
  let N7 := (CXYZ.comp PA).comp RA
  -- First stage: restrict the native associator in its middle slot.
  let middleSource :=
    ((postComp A ey.inv).prodMap IBC).comp CABC
  let middleTarget :=
    (IAy.prodMap CC).comp CAYC
  let H01 := P.prodMap Wyz
  let EM0 : Bicategory.Equivalence
      (H01.comp middleSource) (H01.comp middleTarget) :=
    Pseudofunctor.equivPfWhiskerLeft H01
      (middleAssociatorRestriction
        (T := T) (a := A) (b := y) (c := B) (d := C) ey.inv)
  have hProdS :
      H01.comp ((postComp A ey.inv).prodMap IBC) =
        Wxy.prodMap Wyz := by
    calc
      H01.comp ((postComp A ey.inv).prodMap IBC) =
          (P.comp (postComp A ey.inv)).prodMap (Wyz.comp IBC) :=
        Pseudofunctor.prodMap_comp P (postComp A ey.inv) Wyz IBC
      _ = (P.comp (postComp A ey.inv)).prodMap Wyz :=
        congrArg
          (fun K => (P.comp (postComp A ey.inv)).prodMap K)
          (Pseudofunctor.comp_id' Wyz)
      _ = Wxy.prodMap Wyz := rfl
  have hProdT :
      H01.comp (IAy.prodMap CC) =
        P.prodMap (Wyz.comp CC) := by
    calc
      H01.comp (IAy.prodMap CC) =
          (P.comp IAy).prodMap (Wyz.comp CC) :=
        Pseudofunctor.prodMap_comp P IAy Wyz CC
      _ = P.prodMap (Wyz.comp CC) :=
        congrArg (fun K => K.prodMap (Wyz.comp CC))
          (Pseudofunctor.comp_id' P)
  have h01s : N0 = H01.comp middleSource :=
    (congrArg (fun K => K.comp CABC) hProdS).symm.trans
      (Pseudofunctor.comp_assoc H01
        ((postComp A ey.inv).prodMap IBC) CABC)
  have h01t : N1 = H01.comp middleTarget :=
    (congrArg (fun K => K.comp CAYC) hProdT).symm.trans
      (Pseudofunctor.comp_assoc H01 (IAy.prodMap CC) CAYC)
  let E01 : Bicategory.Equivalence N0 N1 :=
    Bicategory.Equivalence.rebase h01s h01t EM0
  -- Second stage: commute the fixed first and last endpoint factors.
  let EMix : Bicategory.Equivalence (CZ.comp RY) (RB.comp CC) :=
    mixedAssociatorRestriction
      (T := T) (y := y) (B := B) (z := z) (C := C) ey.inv ez.inv
  let ED0 := Pseudofunctor.equivPfWhiskerLeft D EMix.symm
  let ED : Bicategory.Equivalence
      ((D.comp RB).comp CC) ((D.comp CZ).comp RY) :=
    Bicategory.Equivalence.rebase
      (Pseudofunctor.comp_assoc D RB CC)
      (Pseudofunctor.comp_assoc D CZ RY)
      ED0
  let E12 : Bicategory.Equivalence N1 N2 :=
    Pseudofunctor.equivPfWhiskerRight CAYC
      (Pseudofunctor.equivProdMap (Bicategory.Equivalence.id P) ED)
  -- Third stage: combine the two precomposition factors.
  let Ecomp :=
    Tricategory.Precomposition.preCompCompEquiv
      (d := z) ey.inv ey.hom
  let Ecd := Pseudofunctor.equivPfWhiskerRight RY Ecomp.symm
  let E23 : Bicategory.Equivalence N2 N3 :=
    Pseudofunctor.equivPfWhiskerRight CAYC
      (Pseudofunctor.equivProdMap (Bicategory.Equivalence.id P) Ecd)
  -- Fourth stage: cancel the supplied middle inverse/hom comparison.
  let Cyyz : ((y ⟶ y) × (y ⟶ z)) ⥤ᵖ (y ⟶ z) :=
    TricategoryStruct.comp'
  let Efix : Bicategory.Equivalence Kcd Kid :=
    Bicategory.Prod.sectRMapEquivalence Cyyz ey.invHom
  let EfixR := Pseudofunctor.equivPfWhiskerRight RY Efix
  let E34 : Bicategory.Equivalence N3 N4 :=
    Pseudofunctor.equivPfWhiskerRight CAYC
      (Pseudofunctor.equivProdMap (Bicategory.Equivalence.id P) EfixR)
  -- Fifth stage: apply the native left-unitor equivalence.
  let EU0 : Bicategory.Equivalence
      (Kid.comp RY) ((Pseudofunctor.id (y ⟶ z)).comp RY) :=
    Pseudofunctor.equivPfWhiskerRight RY
      (TricategoryData.leftUnitor (B := T) (a := y) (b := z))
  let EU : Bicategory.Equivalence (Kid.comp RY) RY :=
    Bicategory.Equivalence.rebase rfl
      (Pseudofunctor.id_comp' RY).symm EU0
  let E45 : Bicategory.Equivalence N4 N5 :=
    Pseudofunctor.equivPfWhiskerRight CAYC
      (Pseudofunctor.equivProdMap (Bicategory.Equivalence.id P) EU)
  -- Sixth stage: restrict the native associator in its last slot.
  let lastSource := CAYZ.comp RA
  let lastTarget := (IAy.prodMap RY).comp CAYC
  let H56 := P.prodMap Iyz
  let ELast : Bicategory.Equivalence lastSource lastTarget :=
    lastAssociatorRestriction
      (T := T) (a := A) (b := y) (c := z) (d := C) ez.inv
  let EL0 : Bicategory.Equivalence
      (H56.comp lastTarget) (H56.comp lastSource) :=
    Pseudofunctor.equivPfWhiskerLeft H56 ELast.symm
  have hProd56 :
      H56.comp (IAy.prodMap RY) = P.prodMap RY := by
    calc
      H56.comp (IAy.prodMap RY) =
          (P.comp IAy).prodMap (Iyz.comp RY) :=
        Pseudofunctor.prodMap_comp P IAy Iyz RY
      _ = P.prodMap (Iyz.comp RY) :=
        congrArg (fun K => K.prodMap (Iyz.comp RY))
          (Pseudofunctor.comp_id' P)
      _ = P.prodMap RY :=
        congrArg (fun K => P.prodMap K)
          (Pseudofunctor.id_comp' RY)
  have h56s : N5 = H56.comp lastTarget :=
    (congrArg (fun K => K.comp CAYC) hProd56).symm.trans
      (Pseudofunctor.comp_assoc H56 (IAy.prodMap RY) CAYC)
  have h56t : N6 = H56.comp lastSource :=
    Pseudofunctor.comp_assoc H56 CAYZ RA
  let E56 : Bicategory.Equivalence N5 N6 :=
    Bicategory.Equivalence.rebase h56s h56t EL0
  -- Seventh stage: restrict the native associator in its first slot.
  let EFirst : Bicategory.Equivalence
      ((P.prodMap Iyz).comp CAYZ) (CXYZ.comp PA) :=
    firstAssociatorRestriction
      (T := T) (a := A) (b := x₀) (c := y) (d := z) ex.hom
  let E67 : Bicategory.Equivalence N6 N7 :=
    Pseudofunctor.equivPfWhiskerRight RA EFirst
  -- Compose all seven equivalences with their actual chosen higher data.
  let E02 : Bicategory.Equivalence N0 N2 := E01.trans E12
  let E03 : Bicategory.Equivalence N0 N3 := E02.trans E23
  let E04 : Bicategory.Equivalence N0 N4 := E03.trans E34
  let E05 : Bicategory.Equivalence N0 N5 := E04.trans E45
  let E06 : Bicategory.Equivalence N0 N6 := E05.trans E56
  let E07 : Bicategory.Equivalence N0 N7 := E06.trans E67
  let E := Bicategory.Equivalence.rebase rfl
    (Pseudofunctor.comp_assoc CXYZ PA RA).symm E07
  refine ⟨E, ?_⟩
  intro f g
  let pair := (f, g)
  let k1 := assoc₂ (ex.hom ≫ f) ey.inv ((ey.hom ≫ g) ≫ ez.inv)
  let k2 := (ex.hom ≫ f) ◁ₜ assoc₂Inv ey.inv (ey.hom ≫ g) ez.inv
  let k3 := (ex.hom ≫ f) ◁ₜ (assoc₂Inv ey.inv ey.hom g ▷ₜ ez.inv)
  let k4 := (ex.hom ≫ f) ◁ₜ ((ey.invHom.hom ▷ₜ g) ▷ₜ ez.inv)
  let k5 := (ex.hom ≫ f) ◁ₜ (lUnit₂ g ▷ₜ ez.inv)
  let k6 := assoc₂Inv (ex.hom ≫ f) g ez.inv
  let k7 := assoc₂ ex.hom f g ▷ₜ ez.inv
  have h1 : E01.hom.app pair = k1 :=
    Pseudofunctor.rebase_hom_app h01s h01t EM0 pair k1
      (heq_of_eq (middleAssociatorRestriction_hom_app ey.inv (P.obj f) (Wyz.obj g))).symm
  have hD : ED.hom.app g = assoc₂Inv ey.inv (ey.hom ≫ g) ez.inv :=
    Pseudofunctor.rebase_hom_app
      (Pseudofunctor.comp_assoc D RB CC) (Pseudofunctor.comp_assoc D CZ RY) ED0 g
      (assoc₂Inv ey.inv (ey.hom ≫ g) ez.inv)
      (heq_of_eq (mixedAssociatorRestriction_inv_app ey.inv ez.inv (D.obj g))).symm
  have h2 : E12.hom.app pair = k2 := by
    change (TricategoryStruct.preComp (P.obj f) C).map (ED.hom.app g) = k2
    exact congrArg (TricategoryStruct.preComp (P.obj f) C).map hD
  have j3 : E23.hom.app pair ≅ k3 :=
    (TricategoryStruct.preComp (P.obj f) C).map₂Iso
      (RY.map₂Iso (preCompCompEquivInvAppIso ey.inv ey.hom g))
  have h4 : E34.hom.app pair = k4 := rfl
  have hU : EU.hom.app g = RY.map (lUnit₂ g) :=
    Pseudofunctor.rebase_hom_app rfl (Pseudofunctor.id_comp' RY).symm EU0 g
      (RY.map (lUnit₂ g)) HEq.rfl
  have h5 : E45.hom.app pair = k5 := by
    change (TricategoryStruct.preComp (P.obj f) C).map (EU.hom.app g) = k5
    exact congrArg (TricategoryStruct.preComp (P.obj f) C).map hU
  have h6 : E56.hom.app pair = k6 :=
    Pseudofunctor.rebase_hom_app h56s h56t EL0 pair k6
      (heq_of_eq (lastAssociatorRestriction_inv_app ez.inv (P.obj f) g)).symm
  have h7 : E67.hom.app pair = k7 := by
    change RA.map (EFirst.hom.app pair) = k7
    exact congrArg RA.map (firstAssociatorRestriction_hom_app ex.hom f g)
  have read : E.hom.app pair = E07.hom.app pair := by
    change (Bicategory.Equivalence.rebase rfl
      (Pseudofunctor.comp_assoc CXYZ PA RA).symm E07).hom.app pair = E07.hom.app pair
    apply Pseudofunctor.rebase_hom_app
    exact HEq.rfl
  change E.hom.app pair ≅
    (((((k1 ≫ k2) ≫ k3) ≫ k4) ≫ k5) ≫ k6) ≫ k7
  exact eqToIso read ≪≫
    Bicategory.compSevenIso (eqToIso h1) (eqToIso h2) j3 (eqToIso h4) (eqToIso h5)
      (eqToIso h6) (eqToIso h7)


/-- Whole endpoint-composition equivalence induced by three specified internal
biequivalences.  The construction retains the supplied associator, unitor, and
middle inverse/hom comparison data. -/
def endpointCompositionEquiv {A B C x₀ y z : T}
    (ex : TricategoryStruct.SpecifiedBiequivalence A x₀)
    (ey : TricategoryStruct.SpecifiedBiequivalence B y)
    (ez : TricategoryStruct.SpecifiedBiequivalence C z) :
    Bicategory.Equivalence
      ((((preComp ex.hom y).comp (postComp A ey.inv)).prodMap
          ((preComp ey.hom z).comp (postComp B ez.inv))).comp
        (TricategoryStruct.comp' (a := A) (b := B) (c := C)))
      ((TricategoryStruct.comp' (a := x₀) (b := y) (c := z)).comp
        ((preComp ex.hom z).comp (postComp A ez.inv))) :=
  (endpointCompositionConstruction ex ey ez).1

/-- The actual whole endpoint factory component is read from the same construction. -/
def endpointCompositionWordIso
    (ex : SpecifiedBiequivalence A x₀) (ey : SpecifiedBiequivalence B y)
    (ez : SpecifiedBiequivalence C z) (f : x₀ ⟶ y) (g : y ⟶ z) :
    (endpointCompositionEquiv ex ey ez).hom.app (f, g) ≅
      endpointCompositionWord ex ey ez f g :=
  (endpointCompositionConstruction ex ey ez).2 f g

end CategoryTheory.TricategoryData
