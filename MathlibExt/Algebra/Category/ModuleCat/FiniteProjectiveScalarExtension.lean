/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveRestrictedTensorLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Limits and exactness under finite projective scalar extension

Let f : R → S be a homomorphism of commutative rings. If S is finite
projective as an R-module via f, scalar extension X ↦ S ⊗_R X
preserves products, limits, finite colimits, and homology.

The product comparison sends s ⊗ (x_i) to (s ⊗ x_i)_i.
Its forward map commutes with each product projection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uS v w

namespace ModuleCat.FiniteProjectiveScalarExtension

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (f : R →+* S)

/-- The R-module underlying S, with scalar action determined by f. -/
abbrev scalarModule : ModuleCat.{uS} R :=
  (ModuleCat.restrictScalars.{uS} f).obj (ModuleCat.of S S)

/-- Scalar extension is naturally isomorphic to tensoring with the restricted coefficient S. -/
def tensorNatIso :
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) ≅
      ModuleCat.TensorRestriction.functorForMap f (ModuleCat.of S S) :=
  NatIso.ofComponents (fun X => by
    letI : Algebra R S := f.toAlgebra
    exact Iso.refl _) (by
    intro X Y g
    letI : Algebra R S := f.toAlgebra
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    rfl)

/-- Scalar extension is an additive functor. -/
instance additive : (ModuleCat.extendScalars f :
    ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S).Additive :=
  Functor.additive_of_iso (tensorNatIso f).symm

variable [Module.Finite R (scalarModule f)] [Module.Projective R (scalarModule f)]

/-- Finite projectivity of S over R implies that scalar extension preserves finite limits. -/
instance preservesFiniteLimits : PreservesFiniteLimits
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) :=
  preservesFiniteLimits_of_natIso (tensorNatIso f).symm

instance preservesFiniteColimits : PreservesFiniteColimits
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) :=
  preservesFiniteColimits_of_natIso (tensorNatIso f).symm

/-- Scalar extension preserves homology. -/
instance preservesHomology : (ModuleCat.extendScalars f :
    ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S).PreservesHomology := inferInstance

/-- Scalar extension preserves limits of the stated indexing size. -/
instance preservesLimits : PreservesLimitsOfSize.{w, w}
    (ModuleCat.extendScalars f : ModuleCat.{max w v} R ⥤ ModuleCat.{max uS w v} S) where
  preservesLimitsOfShape := by
    intro J _
    exact preservesLimitsOfShape_of_natIso (tensorNatIso f).symm

variable {ι : Type w} (X : ι → ModuleCat.{max w v} R)
local notation "Φ" => (ModuleCat.extendScalars f :
  ModuleCat.{max w v} R ⥤ ModuleCat.{max uS w v} S)

/-- The S-linear isomorphism expressing preservation of the product by scalar extension. -/
def productIso : Φ.obj (∏ᶜ X) ≅ ∏ᶜ (fun i => Φ.obj (X i)) :=
  PreservesProduct.iso Φ X

/-- The forward map is the canonical product comparison. -/
@[simp]
theorem productIso_hom : (productIso f X).hom = piComparison Φ X := rfl

/-- The scalar-extension product comparison commutes with each projection. -/
@[reassoc]
theorem productIso_projection (i : ι) :
    (productIso f X).hom ≫ Pi.π (fun i => Φ.obj (X i)) i = Φ.map (Pi.π X i) :=
  piComparison_π Φ X i

end ModuleCat.FiniteProjectiveScalarExtension
