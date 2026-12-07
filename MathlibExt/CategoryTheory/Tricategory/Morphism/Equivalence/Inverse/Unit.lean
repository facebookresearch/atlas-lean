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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.Inverse.Graph
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Data
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.QuasiInverse


/-!
# Generic chosen inverse graph and unit comparison

The inverse graph uses only an underlying-graph triequivalence criterion.  Its
endpoint word uses only tricategory structure; its collapse adds target
tricategory data; reflection and iota additionally use explicit TrihomData.
-/

@[expose] public section

namespace CategoryTheory.Tricategory.IsUnderlyingGraphTriequivalenceCriterion

open Bicategory Pseudofunctor TricategoryStruct
open scoped Pseudofunctor.StrongTrans

universe xS wS vS uS xT wT vT uT

section StructUnit

variable {S : Type uS} [instS : TricategoryStruct.{xS, wS, vS, uS} S]
variable {T : Type uT} [instT : TricategoryStruct.{xT, wT, vT, uT} T]
variable {G : Tricategory.GraphHom S T}

noncomputable section

/-- The actual left-associated endpoint-transport word at the identity of a
target object. -/
def chosenInverseGraphEndpointWord
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T) :
    G.obj (hG.chosenInverseGraphObj x) ⟶
      G.obj (hG.chosenInverseGraphObj x) := by
  let ax := hG.chosenInverseGraphObj x
  let ex := hG.chosenInverseGraphObjSpecified x
  exact ((preComp ex.hom x).comp (postComp (G.obj ax) ex.inv)).obj (𝟙 x)

theorem chosenInverseGraphEndpointWord_eq
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T) :
    let ex := hG.chosenInverseGraphObjSpecified x
    hG.chosenInverseGraphEndpointWord x =
      (ex.hom ≫ 𝟙 x) ≫ ex.inv :=
  rfl

end


end StructUnit

section DataUnit

variable {S : Type uS} [instS : TricategoryStruct.{xS, wS, vS, uS} S]
variable {T : Type uT} [instT : TricategoryData.{xT, wT, vT, uT} T]
variable {G : Tricategory.GraphHom S T}

noncomputable section

/-- The native right-unitor equivalence at the selected forward cell, mapped
by postcomposition with its specified inverse. -/
def chosenInverseGraphRightUnitImageSpecified
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T) :
    let ex := hG.chosenInverseGraphObjSpecified x
    Bicategory.SpecifiedEquivalence
      (hG.chosenInverseGraphEndpointWord x) (ex.hom ≫ ex.inv) := by
  dsimp only
  let ax := hG.chosenInverseGraphObj x
  let ex := hG.chosenInverseGraphObjSpecified x
  let postR := postComp (G.obj ax) ex.inv
  change Bicategory.SpecifiedEquivalence
    (postR.obj (ex.hom ≫ 𝟙 x)) (postR.obj ex.hom)
  exact postR.mapSpecifiedEquivalence
    (TricategoryData.rUnitEquiv ex.hom).toSpecified

/-- The endpoint word collapses to the identity via the mapped native right
unitor and the supplied `homInv` comparison. -/
def chosenInverseGraphWordToIdSpecified
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T) :
    Bicategory.SpecifiedEquivalence
      (hG.chosenInverseGraphEndpointWord x)
      (𝟙 (G.obj (hG.chosenInverseGraphObj x))) :=
  (hG.chosenInverseGraphRightUnitImageSpecified x).trans
    (hG.chosenInverseGraphObjSpecified x).homInv

end


end DataUnit

end CategoryTheory.Tricategory.IsUnderlyingGraphTriequivalenceCriterion

namespace CategoryTheory.Tricategory.TrihomData

open Bicategory Pseudofunctor TricategoryStruct

universe xS wS vS uS xT wT vT uT

variable {S : Type uS} [instS : TricategoryStruct.{xS, wS, vS, uS} S]
variable {T : Type uT} [instT : TricategoryData.{xT, wT, vT, uT} T]

open IsUnderlyingGraphTriequivalenceCriterion

noncomputable section

/-- Construct the inverse unit from actual object choices and the selected
local hom biequivalences, retaining the supplied cap and actual local counit. -/
noncomputable def inverseIotaOfChoices
    (FD : TrihomData S T) (obj : T → S)
    (e : ∀ x, SpecifiedBiequivalence (FD.obj (obj x)) x)
    (hLocal : ∀ x y : T, (FD.homPf (obj x) (obj y)).IsBiequivalence)
    (x : T) :
    Bicategory.Equivalence (𝟙 (obj x))
      (((inverseGraphOfChoices FD.toGraphHom obj e hLocal).homPf x x).obj
        (𝟙 x)) := by
  let ax := obj x
  let ex : SpecifiedBiequivalence (FD.obj ax) x := e x
  let L : (ax ⟶ ax) ⥤ᵖ (FD.obj ax ⟶ FD.obj ax) := FD.homPf ax ax
  let hL : L.IsBiequivalence := hLocal x x
  let Q : L.QuasiInverse := Pseudofunctor.IsBiequivalence.chosenQuasiInverse hL
  let postR : (FD.obj ax ⟶ x) ⥤ᵖ (FD.obj ax ⟶ FD.obj ax) :=
    @TricategoryStruct.postComp T instT.toTricategoryStruct (FD.obj ax) x
      (FD.obj ax) ex.inv
  let word : FD.obj ax ⟶ FD.obj ax := (ex.hom ≫ 𝟙 x) ≫ ex.inv
  let rightUnit : Bicategory.SpecifiedEquivalence word (ex.hom ≫ ex.inv) :=
    postR.mapSpecifiedEquivalence (TricategoryData.rUnitEquiv ex.hom).toSpecified
  let c : Bicategory.SpecifiedEquivalence word (𝟙 (FD.obj ax)) :=
    rightUnit.trans ex.homInv
  let epsilon : Bicategory.Equivalence (L.obj (Q.inverse.obj word)) word :=
    Bicategory.Equivalence.appEquiv Q.counitEquiv word
  let image : Bicategory.SpecifiedEquivalence
      (L.obj (𝟙 ax)) (L.obj (Q.inverse.obj word)) :=
    (((FD.iota ax).symm.toSpecified).trans c.symm).trans epsilon.symm.toSpecified
  change Bicategory.Equivalence (𝟙 ax) (Q.inverse.obj word)
  exact (L.reflectSpecifiedEquivalence hL.isLocalBiequivalence image).adjointify

/-- The actual mapped inverse-unit hom followed by the selected local counit
is isomorphic to the original inverse unit comparison and inverse word collapse. -/
noncomputable def inverseIotaOfChoicesHomCounitIso
    (FD : TrihomData S T) (obj : T → S)
    (e : ∀ x, SpecifiedBiequivalence (FD.obj (obj x)) x)
    (hLocal : ∀ x y : T, (FD.homPf (obj x) (obj y)).IsBiequivalence)
    (x : T) :
    let ax := obj x
    let ex : SpecifiedBiequivalence (FD.obj ax) x := e x
    let L : (ax ⟶ ax) ⥤ᵖ (FD.obj ax ⟶ FD.obj ax) := FD.homPf ax ax
    let hL : L.IsBiequivalence := hLocal x x
    let Q : L.QuasiInverse := Pseudofunctor.IsBiequivalence.chosenQuasiInverse hL
    let postR : (FD.obj ax ⟶ x) ⥤ᵖ (FD.obj ax ⟶ FD.obj ax) :=
      @TricategoryStruct.postComp T instT.toTricategoryStruct (FD.obj ax) x
        (FD.obj ax) ex.inv
    let word : FD.obj ax ⟶ FD.obj ax := (ex.hom ≫ 𝟙 x) ≫ ex.inv
    let rightUnit : Bicategory.SpecifiedEquivalence word (ex.hom ≫ ex.inv) :=
      postR.mapSpecifiedEquivalence (TricategoryData.rUnitEquiv ex.hom).toSpecified
    let c : Bicategory.SpecifiedEquivalence word (𝟙 (FD.obj ax)) :=
      rightUnit.trans ex.homInv
    let epsilon : Bicategory.Equivalence (L.obj (Q.inverse.obj word)) word :=
      Bicategory.Equivalence.appEquiv Q.counitEquiv word
    L.map (FD.inverseIotaOfChoices obj e hLocal x).hom ≫ epsilon.hom ≅
      (FD.iota ax).inv ≫ c.inv := by
  dsimp only
  let ax := obj x
  let ex : SpecifiedBiequivalence (FD.obj ax) x := e x
  let L : (ax ⟶ ax) ⥤ᵖ (FD.obj ax ⟶ FD.obj ax) := FD.homPf ax ax
  let hL : L.IsBiequivalence := hLocal x x
  let Q : L.QuasiInverse := Pseudofunctor.IsBiequivalence.chosenQuasiInverse hL
  let postR : (FD.obj ax ⟶ x) ⥤ᵖ (FD.obj ax ⟶ FD.obj ax) :=
    @TricategoryStruct.postComp T instT.toTricategoryStruct (FD.obj ax) x
      (FD.obj ax) ex.inv
  let word : FD.obj ax ⟶ FD.obj ax := (ex.hom ≫ 𝟙 x) ≫ ex.inv
  let rightUnit : Bicategory.SpecifiedEquivalence word (ex.hom ≫ ex.inv) :=
    postR.mapSpecifiedEquivalence (TricategoryData.rUnitEquiv ex.hom).toSpecified
  let c : Bicategory.SpecifiedEquivalence word (𝟙 (FD.obj ax)) :=
    rightUnit.trans ex.homInv
  let epsilon : Bicategory.Equivalence (L.obj (Q.inverse.obj word)) word :=
    Bicategory.Equivalence.appEquiv Q.counitEquiv word
  let image : Bicategory.SpecifiedEquivalence
      (L.obj (𝟙 ax)) (L.obj (Q.inverse.obj word)) :=
    (((FD.iota ax).symm.toSpecified).trans c.symm).trans epsilon.symm.toSpecified
  let iota : Bicategory.Equivalence (𝟙 ax) (Q.inverse.obj word) :=
    FD.inverseIotaOfChoices obj e hLocal x
  let k : L.obj (𝟙 ax) ⟶ word := (FD.iota ax).inv ≫ c.inv
  let mapped : L.map iota.hom ≅ k ≫ epsilon.inv := by
    change L.map (L.reflectSpecifiedEquivalence hL.isLocalBiequivalence image).hom ≅
      image.hom
    exact L.reflectSpecifiedEquivalenceHomIso hL.isLocalBiequivalence image
  change L.map iota.hom ≫ epsilon.hom ≅ k
  exact
    Bicategory.whiskerRightIso
      (B := FD.obj ax ⟶ FD.obj ax)
      (a := L.obj (𝟙 ax)) (b := L.obj (Q.inverse.obj word)) (c := word)
      (f := L.map iota.hom) (g := k ≫ epsilon.inv) mapped epsilon.hom ≪≫
    Bicategory.associator
      (B := FD.obj ax ⟶ FD.obj ax)
      (a := L.obj (𝟙 ax)) (b := word) (c := L.obj (Q.inverse.obj word)) (d := word)
      k epsilon.inv epsilon.hom ≪≫
    Bicategory.whiskerLeftIso
      (B := FD.obj ax ⟶ FD.obj ax)
      (a := L.obj (𝟙 ax)) (b := word) (c := word)
      (g := epsilon.inv ≫ epsilon.hom) (h := 𝟙 word) k epsilon.counit ≪≫
    Bicategory.rightUnitor (B := FD.obj ax ⟶ FD.obj ax) k


/-- The complete target-side image of the inverse graph unit. -/
def chosenInverseGraphImageUnitSpecified
    (FD : Tricategory.TrihomData S T)
    (hG : IsUnderlyingGraphTriequivalenceCriterion FD.toGraphHom)
    (x : T) :
    let ax := hG.chosenInverseGraphObj x
    let L := FD.homPf ax ax
    let hL := hG.localBiequivalence ax ax
    let Q := Pseudofunctor.IsBiequivalence.chosenQuasiInverse hL
    let word := hG.chosenInverseGraphEndpointWord x
    Bicategory.SpecifiedEquivalence
      (L.obj (𝟙 ax)) (L.obj (Q.inverse.obj word)) := by
  dsimp only
  let ax := hG.chosenInverseGraphObj x
  let L := FD.homPf ax ax
  let hL := hG.localBiequivalence ax ax
  let Q := Pseudofunctor.IsBiequivalence.chosenQuasiInverse hL
  let word := hG.chosenInverseGraphEndpointWord x
  let iota := FD.iota ax
  let counitAtWord := Bicategory.Equivalence.appEquiv Q.counitEquiv word
  exact ((Bicategory.SpecifiedEquivalence.ofEquivalence iota.symm).trans
    (hG.chosenInverseGraphWordToIdSpecified x).symm).trans
      (Bicategory.SpecifiedEquivalence.ofEquivalence counitAtWord.symm)

/-- Reflect the complete target image through the original local
biequivalence. -/
def chosenInverseGraphUnitSpecified
    (FD : Tricategory.TrihomData S T)
    (hG : IsUnderlyingGraphTriequivalenceCriterion FD.toGraphHom)
    (x : T) :
    let ax := hG.chosenInverseGraphObj x
    let hL := hG.localBiequivalence ax ax
    let Q := Pseudofunctor.IsBiequivalence.chosenQuasiInverse hL
    let word := hG.chosenInverseGraphEndpointWord x
    Bicategory.SpecifiedEquivalence (𝟙 ax) (Q.inverse.obj word) := by
  dsimp only
  let ax := hG.chosenInverseGraphObj x
  let L := FD.homPf ax ax
  let hL := hG.localBiequivalence ax ax
  exact L.reflectSpecifiedEquivalence hL.isLocalBiequivalence
    (FD.chosenInverseGraphImageUnitSpecified hG x)

/-- The whole image comparison for the reflected forward unit cell. -/
def chosenInverseGraphUnitHomImageIso
    (FD : Tricategory.TrihomData S T)
    (hG : IsUnderlyingGraphTriequivalenceCriterion FD.toGraphHom)
    (x : T) :
    let ax := hG.chosenInverseGraphObj x
    let L := FD.homPf ax ax
    L.map (FD.chosenInverseGraphUnitSpecified hG x).hom ≅
      (FD.chosenInverseGraphImageUnitSpecified hG x).hom := by
  dsimp only
  let ax := hG.chosenInverseGraphObj x
  let L := FD.homPf ax ax
  let hL := hG.localBiequivalence ax ax
  exact L.reflectSpecifiedEquivalenceHomIso hL.isLocalBiequivalence
    (FD.chosenInverseGraphImageUnitSpecified hG x)

/-- The selected adjoint unit equivalence in the exact inverse-graph hom
target.  Adjointification retains the raw hom, inverse, and unit. -/
def chosenInverseGraphIota
    (FD : Tricategory.TrihomData S T)
    (hG : IsUnderlyingGraphTriequivalenceCriterion FD.toGraphHom)
    (x : T) :
    let ax := hG.chosenInverseGraphObj x
    Bicategory.Equivalence (𝟙 ax)
      ((hG.chosenInverseGraphHom.homPf x x).obj (𝟙 x)) :=
  FD.inverseIotaOfChoices hG.chosenInverseGraphObj
    hG.chosenInverseGraphObjSpecified
    (fun p q => hG.localBiequivalence
      (hG.chosenInverseGraphObj p) (hG.chosenInverseGraphObj q)) x

@[simp]
theorem chosenInverseGraphIota_hom
    (FD : Tricategory.TrihomData S T)
    (hG : IsUnderlyingGraphTriequivalenceCriterion FD.toGraphHom)
    (x : T) :
    (FD.chosenInverseGraphIota hG x).hom =
      (FD.chosenInverseGraphUnitSpecified hG x).hom :=
  rfl

@[simp]
theorem chosenInverseGraphIota_unit
    (FD : Tricategory.TrihomData S T)
    (hG : IsUnderlyingGraphTriequivalenceCriterion FD.toGraphHom)
    (x : T) :
    (FD.chosenInverseGraphIota hG x).unit =
      (FD.chosenInverseGraphUnitSpecified hG x).unit :=
  rfl

end

end CategoryTheory.Tricategory.TrihomData
