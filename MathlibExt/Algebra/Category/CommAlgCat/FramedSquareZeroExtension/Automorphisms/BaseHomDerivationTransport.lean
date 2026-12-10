/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaseHomComposition
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.Naturality

/-!
# Native derivation transports for mixed-base composition

Composition first restricts the second coefficient map through the first base
map, and then uses the native comparison from iterated to direct restriction.
The same comparison transports precomposition of a derivation. The coefficient
transport is linear over the final source base; base precomposition is linear
over the independently chosen ground ring.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ S₂ : CommAlgCat.{u} k}
  {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁}

/-- The coefficient map for transporting a first-map difference through a second map. -/
def postcompDerivationCoefficient (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) :
    ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁) ⟶
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀) :=
  (ModuleCat.restrictScalars g.hom.toRingHom).map α ≫
    (ModuleCat.restrictScalarsComp'App g.hom.toRingHom f.hom.toRingHom
      (g ≫ f).hom.toRingHom rfl M₀).inv

/-- Native restriction and its composition comparison retain the literal coefficient value. -/
@[simp]
theorem postcompDerivationCoefficient_apply (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀)
    (m : ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier) :
    postcompDerivationCoefficient g f α m =
      (show ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier from
        α (show M₁.carrier from m)) := rfl

/-- Actual postcomposition transports a first-map derivation through its restricted coefficient map. -/
def postcompDerivation (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) :
    Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier →ₗ[↥S₂]
      Derivation k ↥S₂ ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier :=
  (postcompDerivationCoefficient g f α).hom.compDer

/-- Evaluation of the postcomposition transport is the actual second coefficient map. -/
@[simp]
theorem postcompDerivation_apply (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀)
    (d : Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier)
    (s : ↥S₂) :
    postcompDerivation g f α d s =
      (show ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier from
        α (show M₁.carrier from d s)) := rfl

/-- Precompose a second-map derivation and transport from iterated to direct coefficient restriction. -/
def precompDerivation (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀) :
    Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier →ₗ[k]
      Derivation k ↥S₂ ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier :=
  (((ModuleCat.restrictScalarsComp'App g.hom.toRingHom f.hom.toRingHom
    (g ≫ f).hom.toRingHom rfl M₀).inv.hom.compDer).restrictScalars k).comp
      (basePullbackDerivation g)

/-- The mixed-base precomposition transport is literal precomposition on algebra values. -/
@[simp]
theorem precompDerivation_apply (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (s : ↥S₂) :
    precompDerivation g f d s =
      (show ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier from
        d (g.hom s)) := rfl

/-- The composite coefficient map uses exactly the same transport as first-map derivations. -/
theorem compCoefficient_eq_postcompDerivationCoefficient (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    {M₂ : ModuleCat.{u} ↥S₂}
    (β : M₂ ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) :
    compCoefficient g f β α = β ≫ postcompDerivationCoefficient g f α := rfl

/-- Changing a second coefficient map additively changes its native derivation transport additively. -/
theorem postcompDerivation_add_coefficient (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (α β : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) :
    postcompDerivation g f (α + β) = postcompDerivation g f α + postcompDerivation g f β := by
  apply LinearMap.ext
  intro d
  apply Derivation.ext
  intro s
  rfl

/-- The zero second coefficient map annihilates every first-map derivation. -/
@[simp]
theorem postcompDerivation_zero_coefficient (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀) :
    postcompDerivation g f
      (0 : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) = 0 := by
  apply LinearMap.ext
  intro d
  apply Derivation.ext
  intro s
  rfl

end CommAlgCat.FramedSquareZeroExtension.BaseHom
