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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.ImageTransport

import Batteries.Tactic.Lint

/-!
# Public clients for the chosen inverse unit
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.InverseUnitPublicClients

open Category Bicategory
open IsBiequivalence

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Construct the actual chosen point equivalence through the public API. -/
noncomputable def pointEquivalence
    (hF : F.IsBiequivalence) (b : B) :
    (inversePseudofunctor hF).obj (F.obj b) ≌ b :=
  unitPointEquivalence hF b

/-- Whole forward-image Iso of the chosen point cell. -/
noncomputable def pointHomImageIso
    (hF : F.IsBiequivalence) (b : B) :
    F.map (unitPointEquivalence hF b).hom ≅
      (objObjPreimageEquivalence hF (F.obj b)).hom :=
  unitPointHomImageIso hF b

/-- Whole inverse-image Iso of the chosen point cell. -/
noncomputable def pointInvImageIso
    (hF : F.IsBiequivalence) (b : B) :
    F.map (unitPointEquivalence hF b).inv ≅
      (objObjPreimageEquivalence hF (F.obj b)).inv :=
  unitPointInvImageIso hF b

/-- Characteristic hom word of the complete image-dressed transport Iso. -/
theorem imageTransport_hom
    {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    {l₀ : E₀ ⟶ X} {l₁ : E₁ ⟶ Y}
    (i₀ : l₀ ≅ e₀.hom) (i₁ : l₁ ≅ e₁.hom)
    (f : X ⟶ Y) :
    (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
      e₀ e₁ i₀ i₁ f).hom =
      ((Bicategory.SpecifiedEquivalence.transportFunctor e₀ e₁).obj f ◁ i₁.hom) ≫
        (Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₁ f).hom ≫
        (i₀.inv ▷ f) :=
  rfl

/-- Composition client for the image-dressed family. -/
theorem imageTransport_comp
    {E₀ X E₁ Y E₂ Z : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    (e₂ : Bicategory.SpecifiedEquivalence E₂ Z)
    {l₀ : E₀ ⟶ X} {l₁ : E₁ ⟶ Y} {l₂ : E₂ ⟶ Z}
    (i₀ : l₀ ≅ e₀.hom) (i₁ : l₁ ≅ e₁.hom) (i₂ : l₂ ≅ e₂.hom)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((Bicategory.SpecifiedEquivalence.transportMapCompIso e₀ e₁ e₂ f g).hom ▷ l₂) ≫
        Bicategory.leftAdjointSquare.vcomp
          (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
            e₀ e₁ i₀ i₁ f).hom
          (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
            e₁ e₂ i₁ i₂ g).hom =
      (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
        e₀ e₂ i₀ i₂ (f ≫ g)).hom :=
  Bicategory.SpecifiedEquivalence.imageTransportCounit_comp
    e₀ e₁ e₂ i₀ i₁ i₂ f g

/-- Arbitrary-two-cell naturality client for the image-dressed family. -/
theorem imageTransport_naturality
    {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    {l₀ : E₀ ⟶ X} {l₁ : E₁ ⟶ Y}
    (i₀ : l₀ ≅ e₀.hom) (i₁ : l₁ ≅ e₁.hom)
    {f g : X ⟶ Y} (eta : f ⟶ g) :
    ((Bicategory.SpecifiedEquivalence.transportFunctor e₀ e₁).map eta ▷ l₁) ≫
        (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
          e₀ e₁ i₀ i₁ g).hom =
      (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
        e₀ e₁ i₀ i₁ f).hom ≫ (l₀ ◁ eta) :=
  Bicategory.SpecifiedEquivalence.imageTransportCounitIso_naturality
    e₀ e₁ i₀ i₁ eta

/-- Composition across a genuine alternate representative. -/
theorem imageTransport_comp_of_iso
    {E₀ X E₁ Y E₂ Z : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    (e₂ : Bicategory.SpecifiedEquivalence E₂ Z)
    {l₀ : E₀ ⟶ X} {l₁ : E₁ ⟶ Y} {l₂ : E₂ ⟶ Z}
    (i₀ : l₀ ≅ e₀.hom) (i₁ : l₁ ≅ e₁.hom) (i₂ : l₂ ≅ e₂.hom)
    (f : X ⟶ Y) (g : Y ⟶ Z) {q : X ⟶ Z} (xi : q ≅ f ≫ g) :
    ((Bicategory.SpecifiedEquivalence.transportFunctor e₀ e₂).map xi.hom ▷ l₂) ≫
        ((Bicategory.SpecifiedEquivalence.transportMapCompIso e₀ e₁ e₂ f g).hom ▷ l₂) ≫
        Bicategory.leftAdjointSquare.vcomp
          (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
            e₀ e₁ i₀ i₁ f).hom
          (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
            e₁ e₂ i₁ i₂ g).hom ≫
        (l₀ ◁ xi.inv) =
      (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
        e₀ e₂ i₀ i₂ q).hom :=
  Bicategory.SpecifiedEquivalence.imageTransportCounit_comp_of_iso
    e₀ e₁ e₂ i₀ i₁ i₂ f g xi

/-- Actual arbitrary-two-cell StrongTrans field of the chosen unit. -/
theorem unit_naturality
    (hF : F.IsBiequivalence) {b₀ b₁ : B}
    {f g : b₀ ⟶ b₁} (eta : f ⟶ g) :
    let G := inversePseudofunctor hF
    let P := F.comp G
    let I := Pseudofunctor.id B
    let s₀ := (unitPointEquivalence hF b₀).hom
    let s₁ := (unitPointEquivalence hF b₁).hom
    P.map₂ eta ▷ s₁ ≫ (unitNaturalityIso hF g).hom =
      (unitNaturalityIso hF f).hom ≫ s₀ ◁ I.map₂ eta :=
  unitNaturalityIso_naturality hF eta

/-- Actual identity StrongTrans field of the chosen unit. -/
theorem unit_identity (hF : F.IsBiequivalence) (b : B) :
    let G := inversePseudofunctor hF
    let P := F.comp G
    let I := Pseudofunctor.id B
    let s := (unitPointEquivalence hF b).hom
    let N := unitNaturalityIso hF (𝟙 b)
    N.hom ≫ (s ◁ (I.mapId b).hom) =
      ((P.mapId b).hom ▷ s) ≫ (λ_ s).hom ≫ (ρ_ s).inv :=
  unitNaturalityIso_identity hF b

/-- Actual composition StrongTrans field of the chosen unit. -/
theorem unit_composition
    (hF : F.IsBiequivalence) {b₀ b₁ b₂ : B}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    let G := inversePseudofunctor hF
    let P := F.comp G
    let I := Pseudofunctor.id B
    let s₀ := (unitPointEquivalence hF b₀).hom
    let s₁ := (unitPointEquivalence hF b₁).hom
    let s₂ := (unitPointEquivalence hF b₂).hom
    let Nf := unitNaturalityIso hF f
    let Ng := unitNaturalityIso hF g
    let Nfg := unitNaturalityIso hF (f ≫ g)
    Nfg.hom ≫ (s₀ ◁ (I.mapComp f g).hom) =
      ((P.mapComp f g).hom ▷ s₂) ≫
        (α_ (P.map f) (P.map g) s₂).hom ≫
        (P.map f ◁ Ng.hom) ≫
        (α_ (P.map f) s₁ (I.map g)).inv ≫
        (Nf.hom ▷ I.map g) ≫
        (α_ s₀ (I.map f) (I.map g)).hom :=
  unitNaturalityIso_comp hF f g

/-- Object component of the assembled chosen unit StrongTrans. -/
theorem strongTrans_app
    (hF : F.IsBiequivalence) (b : B) :
    (inverseUnitStrongTrans hF).app b =
      (unitPointEquivalence hF b).hom :=
  inverseUnitStrongTrans_app hF b

/-- Whole naturality Iso of the assembled chosen unit StrongTrans. -/
theorem strongTrans_naturality
    (hF : F.IsBiequivalence) {b₀ b₁ : B} (f : b₀ ⟶ b₁) :
    (inverseUnitStrongTrans hF).naturality f =
      unitNaturalityIso hF f :=
  inverseUnitStrongTrans_naturality hF f

end CategoryTheory.Pseudofunctor.InverseUnitPublicClients

#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointEquivalence
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointEquivalence
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointHomImageIso
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointHomImageIso
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointInvImageIso
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointInvImageIso
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_hom
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_hom
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_comp
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_comp
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_naturality
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_naturality
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_comp_of_iso
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_comp_of_iso
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_naturality
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_naturality
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_identity
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_identity
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_composition
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_composition
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.strongTrans_app
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.strongTrans_app
#check CategoryTheory.Pseudofunctor.InverseUnitPublicClients.strongTrans_naturality
#print axioms CategoryTheory.Pseudofunctor.InverseUnitPublicClients.strongTrans_naturality

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointEquivalence,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointHomImageIso,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.pointInvImageIso,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_hom,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_comp,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_naturality,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.imageTransport_comp_of_iso,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_naturality,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_identity,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.unit_composition,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.strongTrans_app,
    ``CategoryTheory.Pseudofunctor.InverseUnitPublicClients.strongTrans_naturality]
  if declarations.size != 12 || declarations.toList.eraseDups.length != 12 then
    throwError "inverse-unit client inventory must have exactly 12 distinct names"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"axioms and unusedArguments: {declarations.size} inverse-unit clients passed"
