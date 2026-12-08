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
# Finite-projective scalar algebras preserve actual products and limits

The native scalar-extension functor is the existing restricted-coefficient
tensor functor at the coefficient S. Its coefficient action is fixed by
the ring map R→S. Finite projectivity of that actual R-module earns
product and limit preservation, together with exactness. The source
carrier height is independent of both ring heights, and the output
height is max of the S-ring height and the source height.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uS v w

namespace ModuleCat.FiniteProjectiveScalarExtension

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (f : R →+* S)

/-- The scalar algebra as the actual R-module determined by f. -/
abbrev scalarModule : ModuleCat.{uS} R :=
  (ModuleCat.restrictScalars.{uS} f).obj (ModuleCat.of S S)

/-- Native scalar extension and the existing restricted-coefficient
engine agree, with the original S-action and tensor maps. -/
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

/-- Native scalar extension inherits additivity from its actual tensor
engine, without rebuilding the coefficient action. -/
instance additive : (ModuleCat.extendScalars f :
    ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S).Additive :=
  Functor.additive_of_iso (tensorNatIso f).symm

variable [Module.Finite R (scalarModule f)] [Module.Projective R (scalarModule f)]

/-- Finite projectivity of the scalar algebra earns finite exactness of
native scalar extension in the independent output universe. -/
instance preservesFiniteLimits : PreservesFiniteLimits
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) :=
  preservesFiniteLimits_of_natIso (tensorNatIso f).symm

instance preservesFiniteColimits : PreservesFiniteColimits
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) :=
  preservesFiniteColimits_of_natIso (tensorNatIso f).symm

/-- The same native functor preserves homology through the earned exactness. -/
instance preservesHomology : (ModuleCat.extendScalars f :
    ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S).PreservesHomology := inferInstance

/-- The scalar algebra preserves every limit of the stated size. Its
finite-projective tensor coefficient is independent of the product index. -/
instance preservesLimits : PreservesLimitsOfSize.{w, w}
    (ModuleCat.extendScalars f : ModuleCat.{max w v} R ⥤ ModuleCat.{max uS w v} S) where
  preservesLimitsOfShape := by
    intro J _
    exact preservesLimitsOfShape_of_natIso (tensorNatIso f).symm

variable {ι : Type w} (X : ι → ModuleCat.{max w v} R)
local notation "Φ" => (ModuleCat.extendScalars f :
  ModuleCat.{max w v} R ⥤ ModuleCat.{max uS w v} S)

/-- The actual S-linear product isomorphism of native scalar extension,
with no product outcome isomorphism supplied as an input. -/
def productIso : Φ.obj (∏ᶜ X) ≅ ∏ᶜ (fun i => Φ.obj (X i)) :=
  PreservesProduct.iso Φ X

/-- Its forward map is the canonical native product comparison. -/
@[simp]
theorem productIso_hom : (productIso f X).hom = piComparison Φ X := rfl

/-- The scalar-extension product comparison retains each original
projection and its native S-linear map. -/
@[reassoc]
theorem productIso_projection (i : ι) :
    (productIso f X).hom ≫ Pi.π (fun i => Φ.obj (X i)) i = Φ.map (Pi.π X i) :=
  piComparison_π Φ X i

end ModuleCat.FiniteProjectiveScalarExtension
