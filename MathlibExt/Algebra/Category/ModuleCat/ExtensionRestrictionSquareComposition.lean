/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.ExtensionRestrictionSquare

/-!
# Composing mixed coefficient-square maps

Two consecutive commuting ring squares give a mixed extension/restriction
map for the outer square. It agrees with the two successive mixed maps,
including the native composition isomorphisms for restriction of scalars.

The equality holds on arbitrary coefficient modules. Its functor form retains
the actual associators, and ordinary right derivation carries the same chain
of coefficient transformations in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR₀ uR₁ uR₂ uS₀ uS₁ uS₂ v uC vC

namespace ModuleCat

variable {R₀ : Type uR₀} [CommRing R₀] {R₁ : Type uR₁} [CommRing R₁]
  {R₂ : Type uR₂} [CommRing R₂] {S₀ : Type uS₀} [CommRing S₀]
  {S₁ : Type uS₁} [CommRing S₁] {S₂ : Type uS₂} [CommRing S₂]
  (f₀ : R₀ →+* S₀) (f₁ : R₁ →+* S₁) (f₂ : R₂ →+* S₂)
  (r₀₁ : R₀ →+* R₁) (r₁₂ : R₁ →+* R₂)
  (s₀₁ : S₀ →+* S₁) (s₁₂ : S₁ →+* S₂)
  (h₀₁ : f₁.comp r₀₁ = s₀₁.comp f₀) (h₁₂ : f₂.comp r₁₂ = s₁₂.comp f₁)

local notation "MR₀" => ModuleCat.{max v uR₀ uR₁ uR₂ uS₀ uS₁ uS₂} R₀
local notation "MR₁" => ModuleCat.{max v uR₀ uR₁ uR₂ uS₀ uS₁ uS₂} R₁
local notation "MR₂" => ModuleCat.{max v uR₀ uR₁ uR₂ uS₀ uS₁ uS₂} R₂
local notation "MS₀" => ModuleCat.{max v uR₀ uR₁ uR₂ uS₀ uS₁ uS₂} S₀
local notation "MS₁" => ModuleCat.{max v uR₀ uR₁ uR₂ uS₀ uS₁ uS₂} S₁
local notation "MS₂" => ModuleCat.{max v uR₀ uR₁ uR₂ uS₀ uS₁ uS₂} S₂
local notation "L₀" => (extendScalars f₀ : MR₀ ⥤ MS₀)
local notation "L₁" => (extendScalars f₁ : MR₁ ⥤ MS₁)
local notation "L₂" => (extendScalars f₂ : MR₂ ⥤ MS₂)
local notation "R₀₁" => (restrictScalars r₀₁ : MR₁ ⥤ MR₀)
local notation "R₁₂" => (restrictScalars r₁₂ : MR₂ ⥤ MR₁)
local notation "R₀₂" => (restrictScalars (r₁₂.comp r₀₁) : MR₂ ⥤ MR₀)
local notation "Q₀₁" => (restrictScalars s₀₁ : MS₁ ⥤ MS₀)
local notation "Q₁₂" => (restrictScalars s₁₂ : MS₂ ⥤ MS₁)
local notation "Q₀₂" => (restrictScalars (s₁₂.comp s₀₁) : MS₂ ⥤ MS₀)
local notation "rCmp" => (restrictScalarsComp r₀₁ r₁₂ : R₀₂ ≅ R₁₂ ⋙ R₀₁)
local notation "sCmp" => (restrictScalarsComp s₀₁ s₁₂ : Q₀₂ ≅ Q₁₂ ⋙ Q₀₁)
local notation "h₀₂" => (show f₂.comp (r₁₂.comp r₀₁) = (s₁₂.comp s₀₁).comp f₀ by
  ext x
  change f₂ (r₁₂ (r₀₁ x)) = s₁₂ (s₀₁ (f₀ x))
  exact (congrArg (fun k => k (r₀₁ x)) h₁₂).trans
    (congrArg s₁₂ (congrArg (fun k => k x) h₀₁)))
local notation "β₀₁" => (extendRestrictScalarsSquareMap f₀ r₀₁ f₁ s₀₁ h₀₁ :
  R₀₁ ⋙ L₀ ⟶ L₁ ⋙ Q₀₁)
local notation "β₁₂" => (extendRestrictScalarsSquareMap f₁ r₁₂ f₂ s₁₂ h₁₂ :
  R₁₂ ⋙ L₁ ⟶ L₂ ⋙ Q₁₂)
local notation "β₀₂" => (extendRestrictScalarsSquareMap f₀ (r₁₂.comp r₀₁)
  f₂ (s₁₂.comp s₀₁) h₀₂ : R₀₂ ⋙ L₀ ⟶ L₂ ⋙ Q₀₂)
local notation "a₀" => (extendRestrictScalarsAdj f₀ :
  L₀ ⊣ (restrictScalars f₀ : MS₀ ⥤ MR₀))

/-- The outer mixed map equals the two successive mixed maps, with the
original restriction-composition maps at its source and target. -/
@[reassoc]
theorem extendRestrictScalarsSquareMap_comp_app (M : MR₂) :
    β₀₂.app M = L₀.map (rCmp.hom.app M) ≫ β₀₁.app (R₁₂.obj M) ≫
      Q₀₁.map (β₁₂.app M) ≫ sCmp.inv.app (L₂.obj M) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change β₀₂.app M (a₀.unit.app (R₀₂.obj M) m) =
    sCmp.inv.app (L₂.obj M) (β₁₂.app M
      (β₀₁.app (R₁₂.obj M) (L₀.map (rCmp.hom.app M)
        (a₀.unit.app (R₀₂.obj M) m))))
  have hu : L₀.map (rCmp.hom.app M) (a₀.unit.app (R₀₂.obj M) m) =
      a₀.unit.app ((R₁₂ ⋙ R₀₁).obj M) m := by
    have hn := congrArg (fun k => k m) (a₀.unit.naturality (rCmp.hom.app M))
    exact hn.symm
  simpa only [extendRestrictScalarsSquareMap_unit_apply, hu]

/-- The native functor associators identify composition of the two mixed
coefficient transformations with the outer ring-square transformation. -/
theorem extendRestrictScalarsSquareMap_comp :
    β₀₂ = Functor.whiskerRight rCmp.hom L₀ ≫
      (Functor.associator R₁₂ R₀₁ L₀).hom ≫ Functor.whiskerLeft R₁₂ β₀₁ ≫
      (Functor.associator R₁₂ L₁ Q₀₁).inv ≫ Functor.whiskerRight β₁₂ Q₀₁ ≫
      (Functor.associator L₂ Q₁₂ Q₀₁).hom ≫ Functor.whiskerLeft L₂ sCmp.inv := by
  apply NatTrans.ext
  funext M
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc] using
    extendRestrictScalarsSquareMap_comp_app f₀ f₁ f₂ r₀₁ r₁₂ s₀₁ s₁₂ h₀₁ h₁₂ M

section DerivedCoefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- Ordinary right derivation carries the same native mixed-map composition
chain in every degree, including both restriction maps and all associators. -/
@[reassoc]
theorem rightDerived_extendRestrictScalarsSquareMap_comp
    (F : C ⥤ MR₂) [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (Functor.whiskerLeft F β₀₂) n).app X =
      (NatTrans.rightDerived (Functor.whiskerLeft F
        (Functor.whiskerRight rCmp.hom L₀)) n).app X ≫
      (NatTrans.rightDerived (Functor.whiskerLeft F
        (Functor.associator R₁₂ R₀₁ L₀).hom) n).app X ≫
      (NatTrans.rightDerived (Functor.whiskerLeft F
        (Functor.whiskerLeft R₁₂ β₀₁)) n).app X ≫
      (NatTrans.rightDerived (Functor.whiskerLeft F
        (Functor.associator R₁₂ L₁ Q₀₁).inv) n).app X ≫
      (NatTrans.rightDerived (Functor.whiskerLeft F
        (Functor.whiskerRight β₁₂ Q₀₁)) n).app X ≫
      (NatTrans.rightDerived (Functor.whiskerLeft F
        (Functor.associator L₂ Q₁₂ Q₀₁).hom) n).app X ≫
      (NatTrans.rightDerived (Functor.whiskerLeft F
        (Functor.whiskerLeft L₂ sCmp.inv)) n).app X := by
  have hc := congrArg (Functor.whiskerLeft F)
    (extendRestrictScalarsSquareMap_comp f₀ f₁ f₂ r₀₁ r₁₂ s₀₁ s₁₂ h₀₁ h₁₂)
  simpa only [Functor.whiskerLeft_comp, NatTrans.rightDerived_comp, NatTrans.comp_app] using
    congrArg (fun α => (NatTrans.rightDerived α n).app X) hc

end DerivedCoefficients

end ModuleCat
