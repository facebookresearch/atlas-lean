/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomTorsorComposition
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomAffineCoordinates

/-!
# Affine composition of actual base-relative extension maps

Postcomposition is affine over the final source base, with linear part the
restricted coefficient map on derivations. Precomposition is affine over the
independent ground ring, with linear part native base precomposition. The two
references in the coordinate formula are actual maps, not assumed isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ S₂ : CommAlgCat.{u} k}
  {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁} {M₂ : ModuleCat.{u} ↥S₂}
  {f : S₁ ⟶ S₀} {g : S₂ ⟶ S₁}
  {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
  {β : M₂ ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj M₁}
  {e₀ : FramedSquareZeroExtension S₀ M₀}
  {e₁ : FramedSquareZeroExtension S₁ M₁} {e₂ : FramedSquareZeroExtension S₂ M₂}

section Postcomposition

variable [Nonempty (BaseHom g β e₂ e₁)]

/-- Actual postcomposition is affine, with linear part given by the actual restricted coefficient map. -/
def postcompAffineMap (r : BaseHom f α e₁ e₀) :
    letI : Nonempty (BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀) :=
      ⟨(Classical.choice (inferInstance : Nonempty (BaseHom g β e₂ e₁))).comp r⟩
    BaseHom g β e₂ e₁ →ᵃ[↥S₂]
      BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀ := by
  letI : Nonempty (BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀) :=
    ⟨(Classical.choice (inferInstance : Nonempty (BaseHom g β e₂ e₁))).comp r⟩
  exact
    { toFun := fun q => q.comp r
      linear := postcompDerivation g f α
      map_vadd' := by
        intro q d
        exact derivation_vadd_comp d q r }

/-- The affine map retains the original mixed-base composition. -/
@[simp]
theorem postcompAffineMap_apply (r : BaseHom f α e₁ e₀) (q : BaseHom g β e₂ e₁) :
    (postcompAffineMap r).toFun q = q.comp r := rfl

/-- The affine linear part is the native restricted coefficient transport. -/
@[simp]
theorem postcompAffineMap_linear (r : BaseHom f α e₁ e₀) :
    (postcompAffineMap r).linear = postcompDerivation g f α := rfl

end Postcomposition

section Precomposition

variable [Nonempty (BaseHom f α e₁ e₀)]

/-- Actual precomposition is affine over the independently chosen ground ring. -/
def precompAffineMap (q : BaseHom g β e₂ e₁) :
    letI : Nonempty (BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀) :=
      ⟨q.comp (Classical.choice (inferInstance : Nonempty (BaseHom f α e₁ e₀)))⟩
    BaseHom f α e₁ e₀ →ᵃ[k]
      BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀ := by
  letI : Nonempty (BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀) :=
    ⟨q.comp (Classical.choice (inferInstance : Nonempty (BaseHom f α e₁ e₀)))⟩
  exact
    { toFun := fun r => q.comp r
      linear := precompDerivation g f
      map_vadd' := by
        intro r d
        exact comp_derivation_vadd d q r }

/-- The precomposition affine map uses the actual first map. -/
@[simp]
theorem precompAffineMap_apply (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    (precompAffineMap q).toFun r = q.comp r := rfl

/-- Its native linear part is the ground-ring-linear base-precomposition map. -/
@[simp]
theorem precompAffineMap_linear (q : BaseHom g β e₂ e₁) :
    (precompAffineMap q).linear = precompDerivation g f := rfl

end Precomposition

/-- The linear map on the pair of actual reference coordinates gives the complete composition rule. -/
def compositionCoordinateLinearMap :
    (Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier ×
      Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) →ₗ[k]
        Derivation k ↥S₂
          ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier :=
  LinearMap.coprod ((postcompDerivation g f α).restrictScalars k) (precompDerivation g f)

/-- The two contributions are restricted coefficient transport and literal base precomposition. -/
@[simp]
theorem compositionCoordinateLinearMap_apply
    (d₁ : Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier)
    (d₀ : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) :
    compositionCoordinateLinearMap (f := f) (g := g) (α := α) (d₁, d₀) =
      postcompDerivation g f α d₁ + precompDerivation g f d₀ := rfl

/-- Relative to the actual composite reference, composition is exactly the native linear coordinate rule. -/
theorem compositionCoordinateLinearMap_reference
    (q₀ q : BaseHom g β e₂ e₁) (r₀ r : BaseHom f α e₁ e₀) :
    derivationEquivOf (q₀.comp r₀) (q.comp r) =
      compositionCoordinateLinearMap (f := f) (g := g) (α := α)
        (derivationEquivOf q₀ q, derivationEquivOf r₀ r) :=
  derivationEquivOf_comp q₀ q r₀ r

/-- Reconstructing both source coordinates and composing agrees with reconstructing the computed coordinate. -/
theorem compositionCoordinateLinearMap_reconstruct
    (q₀ : BaseHom g β e₂ e₁) (r₀ : BaseHom f α e₁ e₀)
    (d₁ : Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier)
    (d₀ : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) :
    ((derivationEquivOf q₀).symm d₁).comp ((derivationEquivOf r₀).symm d₀) =
      (derivationEquivOf (q₀.comp r₀)).symm
        (compositionCoordinateLinearMap (f := f) (g := g) (α := α) (d₁, d₀)) :=
  derivation_vadd_comp_derivation_vadd d₁ d₀ q₀ r₀

end CommAlgCat.FramedSquareZeroExtension.BaseHom
