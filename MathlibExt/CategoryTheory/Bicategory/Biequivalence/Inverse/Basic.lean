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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Transport

/-!
# Chosen inverse hom data of a biequivalence

For an actual biequivalence, choose object representatives and their
adjoint equivalences. Conjugation followed by the native local category
inverse gives an actual PrelaxFunctor, retaining all original two-cells.
The identity and composition isomorphisms are specified fully faithful
lifts. This module does not construct an inverse pseudofunctor or a
QuasiInverse. All six input universe levels remain independent.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- A chosen source object together with the actual adjoint equivalence from
its image to the requested target object. -/
noncomputable def objectPreimageData (hF : F.IsBiequivalence) (c : C) :
    Σ b : B, F.obj b ≌ c :=
  ⟨(hF.biessSurj c).choose, (hF.biessSurj c).choose_spec.some⟩

/-- The chosen source object over `c`. -/
noncomputable def objPreimage (hF : F.IsBiequivalence) (c : C) : B :=
  (objectPreimageData hF c).1

/-- The chosen adjoint equivalence `F (objPreimage c) ≌ c`. -/
noncomputable def objObjPreimageEquivalence (hF : F.IsBiequivalence) (c : C) :
    F.obj (objPreimage hF c) ≌ c :=
  (objectPreimageData hF c).2

/-- Right-associated transport `f ↦ e_c.hom ≫ (f ≫ e_d.inv)`. -/
noncomputable def homTransport (hF : F.IsBiequivalence) (c d : C) :
    (c ⟶ d) ⥤ (F.obj (objPreimage hF c) ⟶ F.obj (objPreimage hF d)) :=
  Bicategory.SpecifiedEquivalence.transportFunctor
    (objObjPreimageEquivalence hF c).toSpecified
    (objObjPreimageEquivalence hF d).toSpecified

@[simp]
theorem homTransport_obj (hF : F.IsBiequivalence) (c d : C) (f : c ⟶ d) :
    (homTransport hF c d).obj f =
      (objObjPreimageEquivalence hF c).hom ≫
        (f ≫ (objObjPreimageEquivalence hF d).inv) :=
  rfl

@[simp]
theorem homTransport_map (hF : F.IsBiequivalence) (c d : C)
    {f g : c ⟶ d} (η : f ⟶ g) :
    (homTransport hF c d).map η =
      (objObjPreimageEquivalence hF c).hom ◁
        (η ▷ (objObjPreimageEquivalence hF d).inv) :=
  rfl

/-- Transport of an identity is isomorphic to the identity at the chosen image
object. -/
noncomputable def homTransportMapIdIso (hF : F.IsBiequivalence) (c : C) :
    (homTransport hF c c).obj (𝟙 c) ≅ 𝟙 (F.obj (objPreimage hF c)) := by
  let e := objObjPreimageEquivalence hF c
  change e.hom ≫ (𝟙 c ≫ e.inv) ≅ 𝟙 (F.obj (objPreimage hF c))
  exact Bicategory.whiskerLeftIso e.hom (λ_ e.inv) ≪≫ e.unit.symm

@[simp]
theorem homTransportMapIdIso_hom (hF : F.IsBiequivalence) (c : C) :
    (homTransportMapIdIso hF c).hom =
      (objObjPreimageEquivalence hF c).hom ◁
          (λ_ (objObjPreimageEquivalence hF c).inv).hom ≫
        (objObjPreimageEquivalence hF c).unit.inv :=
  rfl

@[simp]
theorem homTransportMapIdIso_inv (hF : F.IsBiequivalence) (c : C) :
    (homTransportMapIdIso hF c).inv =
      (objObjPreimageEquivalence hF c).unit.hom ≫
        (objObjPreimageEquivalence hF c).hom ◁
          (λ_ (objObjPreimageEquivalence hF c).inv).inv :=
  rfl

/-- Transport of a composite is isomorphic to the composite of the transports,
with the chosen counit inserted at the actual middle object. -/
noncomputable def homTransportMapCompIso (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    (homTransport hF c k).obj (f ≫ g) ≅
      (homTransport hF c d).obj f ≫ (homTransport hF d k).obj g :=
  Bicategory.SpecifiedEquivalence.transportMapCompIso
    (objObjPreimageEquivalence hF c).toSpecified
    (objObjPreimageEquivalence hF d).toSpecified
    (objObjPreimageEquivalence hF k).toSpecified f g

@[simp]
theorem homTransportMapCompIso_hom (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    let ec := objObjPreimageEquivalence hF c
    let ed := objObjPreimageEquivalence hF d
    let ek := objObjPreimageEquivalence hF k
    let q := g ≫ ek.inv
    let s₁ := Bicategory.whiskerLeftIso ec.hom (α_ f g ek.inv)
    let s₂ := Bicategory.whiskerLeftIso ec.hom
      (Bicategory.whiskerLeftIso f
        ((λ_ q).symm ≪≫ Bicategory.whiskerRightIso ed.counit.symm q))
    let s₃ := Bicategory.whiskerLeftIso ec.hom
      (Bicategory.whiskerLeftIso f (α_ ed.inv ed.hom q) ≪≫
        (α_ f ed.inv (ed.hom ≫ q)).symm)
    let s₄ := (α_ ec.hom (f ≫ ed.inv) (ed.hom ≫ q)).symm
    (homTransportMapCompIso hF f g).hom = s₁.hom ≫ s₂.hom ≫ s₃.hom ≫ s₄.hom :=
  rfl

@[simp]
theorem homTransportMapCompIso_inv (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    let ec := objObjPreimageEquivalence hF c
    let ed := objObjPreimageEquivalence hF d
    let ek := objObjPreimageEquivalence hF k
    let q := g ≫ ek.inv
    let s₁ := Bicategory.whiskerLeftIso ec.hom (α_ f g ek.inv)
    let s₂ := Bicategory.whiskerLeftIso ec.hom
      (Bicategory.whiskerLeftIso f
        ((λ_ q).symm ≪≫ Bicategory.whiskerRightIso ed.counit.symm q))
    let s₃ := Bicategory.whiskerLeftIso ec.hom
      (Bicategory.whiskerLeftIso f (α_ ed.inv ed.hom q) ≪≫
        (α_ f ed.inv (ed.hom ≫ q)).symm)
    let s₄ := (α_ ec.hom (f ≫ ed.inv) (ed.hom ≫ q)).symm
    (homTransportMapCompIso hF f g).inv =
      ((s₄.inv ≫ s₃.inv) ≫ s₂.inv) ≫ s₁.inv :=
  rfl

theorem homTransport_isEquivalence (hF : F.IsBiequivalence) (c d : C) :
    (homTransport hF c d).IsEquivalence := by
  simpa only [homTransport] using
    Bicategory.SpecifiedEquivalence.transportFunctor_isEquivalence
      (objObjPreimageEquivalence hF c).toSpecified
      (objObjPreimageEquivalence hF d).toSpecified

/-- The local functor of `F` between the chosen preimages of `c` and `d`. -/
noncomputable def localMap (hF : F.IsBiequivalence) (c d : C) :
    (objPreimage hF c ⟶ objPreimage hF d) ⥤
      (F.obj (objPreimage hF c) ⟶ F.obj (objPreimage hF d)) :=
  F.toPrelaxFunctor.mapFunctor (objPreimage hF c) (objPreimage hF d)

theorem localMap_isEquivalence (hF : F.IsBiequivalence) (c d : C) :
    (localMap hF c d).IsEquivalence := by
  simpa only [localMap] using
    hF.mapFunctor_isEquivalence (objPreimage hF c) (objPreimage hF d)

/-- `localMap hF c d` as an equivalence of hom categories: a biequivalence is
locally an equivalence. -/
noncomputable def localMapEquivalence (hF : F.IsBiequivalence) (c d : C) :
    (objPreimage hF c ⟶ objPreimage hF d) ≌
      (F.obj (objPreimage hF c) ⟶ F.obj (objPreimage hF d)) := by
  letI : (localMap hF c d).IsEquivalence := localMap_isEquivalence hF c d
  exact Functor.asEquivalence (localMap hF c d)

/-- The inverse on hom categories: `homTransport` followed by the inverse of
`localMapEquivalence`. -/
noncomputable def inverseHomFunctor (hF : F.IsBiequivalence) (c d : C) :
    (c ⟶ d) ⥤ (objPreimage hF c ⟶ objPreimage hF d) :=
  homTransport hF c d ⋙ (localMapEquivalence hF c d).inverse

/-- The chosen inverse prelax functor: `objPreimage` on objects and
`inverseHomFunctor` on hom categories. -/
noncomputable def inversePrelax (hF : F.IsBiequivalence) : PrelaxFunctor C B :=
  PrelaxFunctor.mkOfHomFunctors
    (fun c => objPreimage hF c)
    (fun c d => inverseHomFunctor hF c d)

@[simp]
theorem inversePrelax_obj (hF : F.IsBiequivalence) (c : C) :
    (inversePrelax hF).obj c = objPreimage hF c :=
  rfl

theorem inversePrelax_mapFunctor (hF : F.IsBiequivalence) (c d : C) :
    (inversePrelax hF).mapFunctor c d = inverseHomFunctor hF c d :=
  rfl

@[simp]
theorem inversePrelax_map (hF : F.IsBiequivalence) {c d : C} (f : c ⟶ d) :
    (inversePrelax hF).map f =
      (localMapEquivalence hF c d).inverse.obj ((homTransport hF c d).obj f) :=
  rfl

/-- `F` applied to the inverse's image of `f` is isomorphic to the transported
`f`, by the counit of `localMapEquivalence`. -/
noncomputable def inversePrelaxMapIso (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    F.map ((inversePrelax hF).map f) ≅ (homTransport hF c d).obj f := by
  let E := localMapEquivalence hF c d
  let Wf := (homTransport hF c d).obj f
  change E.functor.obj (E.inverse.obj Wf) ≅ Wf
  exact E.counitIso.app Wf

/-- Naturality of the actual pointwise local-counit comparison. -/
theorem inversePrelaxMapIso_naturality (hF : F.IsBiequivalence)
    {c d : C} {f g : c ⟶ d} (η : f ⟶ g) :
    F.map₂ ((inversePrelax hF).map₂ η) ≫ (inversePrelaxMapIso hF g).hom =
      (inversePrelaxMapIso hF f).hom ≫ (homTransport hF c d).map η := by
  let E := localMapEquivalence hF c d
  let Wf := (homTransport hF c d).obj f
  let Wg := (homTransport hF c d).obj g
  change E.functor.map (E.inverse.map ((homTransport hF c d).map η)) ≫
      E.counitIso.hom.app Wg =
    E.counitIso.hom.app Wf ≫ (homTransport hF c d).map η
  exact E.counitIso.hom.naturality ((homTransport hF c d).map η)

/-- `localMap hF c d` is fully faithful, since it is an equivalence. -/
noncomputable def localMapFullyFaithful (hF : F.IsBiequivalence) (c d : C) :
    (localMap hF c d).FullyFaithful := by
  letI : (localMap hF c d).IsEquivalence := localMap_isEquivalence hF c d
  exact Functor.FullyFaithful.ofFullyFaithful (localMap hF c d)

/-- The identity comparison after applying `F`, composed from
`inversePrelaxMapIso`, `homTransportMapIdIso` and `F.mapId`. -/
noncomputable def inversePrelaxMapIdImageIso (hF : F.IsBiequivalence) (c : C) :
    F.map ((inversePrelax hF).map (𝟙 c)) ≅
      F.map (𝟙 (objPreimage hF c)) :=
  inversePrelaxMapIso hF (𝟙 c) ≪≫
    homTransportMapIdIso hF c ≪≫
    (F.mapId (objPreimage hF c)).symm

@[simp]
theorem inversePrelaxMapIdImageIso_hom (hF : F.IsBiequivalence) (c : C) :
    (inversePrelaxMapIdImageIso hF c).hom =
      (inversePrelaxMapIso hF (𝟙 c)).hom ≫
        (homTransportMapIdIso hF c).hom ≫
        (F.mapId (objPreimage hF c)).inv :=
  rfl

/-- The identity isomorphism of `inversePrelax`: the preimage of
`inversePrelaxMapIdImageIso` under the fully faithful `localMap`. -/
noncomputable def inversePrelaxMapIdIso (hF : F.IsBiequivalence) (c : C) :
    (inversePrelax hF).map (𝟙 c) ≅ 𝟙 (objPreimage hF c) :=
  (localMapFullyFaithful hF c c).preimageIso
    (inversePrelaxMapIdImageIso hF c)

@[simp]
theorem inversePrelaxMapIdIso_hom_map (hF : F.IsBiequivalence) (c : C) :
    (localMap hF c c).map (inversePrelaxMapIdIso hF c).hom =
      (inversePrelaxMapIdImageIso hF c).hom := by
  change (localMap hF c c).map
    ((localMapFullyFaithful hF c c).preimage
      (inversePrelaxMapIdImageIso hF c).hom) = _
  exact (localMapFullyFaithful hF c c).map_preimage _

@[simp]
theorem inversePrelaxMapIdIso_inv_map (hF : F.IsBiequivalence) (c : C) :
    (localMap hF c c).map (inversePrelaxMapIdIso hF c).inv =
      (inversePrelaxMapIdImageIso hF c).inv := by
  change (localMap hF c c).map
    ((localMapFullyFaithful hF c c).preimage
      (inversePrelaxMapIdImageIso hF c).inv) = _
  exact (localMapFullyFaithful hF c c).map_preimage _

/-- The composition comparison after applying `F`, composed from
`inversePrelaxMapIso`, `homTransportMapCompIso` and `F.mapComp`. -/
noncomputable def inversePrelaxMapCompImageIso (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    F.map ((inversePrelax hF).map (f ≫ g)) ≅
      F.map ((inversePrelax hF).map f ≫ (inversePrelax hF).map g) :=
  inversePrelaxMapIso hF (f ≫ g) ≪≫
    homTransportMapCompIso hF f g ≪≫
    Bicategory.whiskerRightIso (inversePrelaxMapIso hF f).symm
      ((homTransport hF d k).obj g) ≪≫
    Bicategory.whiskerLeftIso (F.map ((inversePrelax hF).map f))
      (inversePrelaxMapIso hF g).symm ≪≫
    (F.mapComp ((inversePrelax hF).map f) ((inversePrelax hF).map g)).symm

@[simp]
theorem inversePrelaxMapCompImageIso_hom (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    (inversePrelaxMapCompImageIso hF f g).hom =
      (inversePrelaxMapIso hF (f ≫ g)).hom ≫
      (homTransportMapCompIso hF f g).hom ≫
      ((inversePrelaxMapIso hF f).inv ▷ (homTransport hF d k).obj g) ≫
      (F.map ((inversePrelax hF).map f) ◁ (inversePrelaxMapIso hF g).inv) ≫
      (F.mapComp ((inversePrelax hF).map f) ((inversePrelax hF).map g)).inv :=
  rfl

/-- The composition isomorphism of `inversePrelax`: the preimage of
`inversePrelaxMapCompImageIso` under the fully faithful `localMap`. -/
noncomputable def inversePrelaxMapCompIso (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    (inversePrelax hF).map (f ≫ g) ≅
      (inversePrelax hF).map f ≫ (inversePrelax hF).map g :=
  (localMapFullyFaithful hF c k).preimageIso
    (inversePrelaxMapCompImageIso hF f g)

@[simp]
theorem inversePrelaxMapCompIso_hom_map (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    (localMap hF c k).map (inversePrelaxMapCompIso hF f g).hom =
      (inversePrelaxMapCompImageIso hF f g).hom := by
  change (localMap hF c k).map
    ((localMapFullyFaithful hF c k).preimage
      (inversePrelaxMapCompImageIso hF f g).hom) = _
  exact (localMapFullyFaithful hF c k).map_preimage _

@[simp]
theorem inversePrelaxMapCompIso_inv_map (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    (localMap hF c k).map (inversePrelaxMapCompIso hF f g).inv =
      (inversePrelaxMapCompImageIso hF f g).inv := by
  change (localMap hF c k).map
    ((localMapFullyFaithful hF c k).preimage
      (inversePrelaxMapCompImageIso hF f g).inv) = _
  exact (localMapFullyFaithful hF c k).map_preimage _

end CategoryTheory.Pseudofunctor.IsBiequivalence
