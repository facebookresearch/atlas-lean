/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.TensorTotalProjection
public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.DerivedScalarRestriction

/-!
# Nonflat scalar base change for full-derived fixed tensor

Restriction of scalars is exact, so it descends to the full derived category of arbitrary
unbounded coefficients. An actual bounded-above projective complex remains projective after
scalar extension by the native extension-restriction adjunction. Its extended complex is
therefore uniformly K-flat over the target ring, without assuming that ring flat over R.

The actual balanced tensor-total comparison then descends to a natural isomorphism between
restricted base-changed tensor and original tensor on restricted coefficients. The unit
readout computes the actual extended projective complex. No extension of an ordinary model
augmentation is asserted to remain a quasi-isomorphism.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Scalar extension preserves bounded-projective K-flatness over the target scalar ring,
with projectivity earned by the exact restriction adjoint rather than scalar flatness. -/
theorem extended_uniform_isKFlat (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    IsKFlat ((extension f).obj P) := by
  letI : ((extension f).obj P).IsStrictlyLE d :=
    extended_isStrictlyLE.{u, u, 0} f P d
  letI : ∀ i : ℤ, Projective (((extension f).obj P).X i) :=
    fun i => extended_term_projective.{u, u, 0} f P i
  exact boundedProjective_uniform_isKFlat _ d

variable [HasDerivedCategory (ModuleCat.{u} R)] [HasDerivedCategory (ModuleCat.{u} S)]

/-- Native exact scalar restriction on the full derived category in the common scalar world. -/
abbrev derivedRestriction (f : R →+* S) :
    DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  scalarDerivedRestriction.{u, u, 0} f

/-- Exact restriction is computed on each actual unbounded coefficient representative. -/
abbrev derivedRestrictionComputation (f : R →+* S) :
    DerivedCategory.Q ⋙ derivedRestriction f ≅ restriction f ⋙ DerivedCategory.Q :=
  scalarDerivedRestrictionComputation.{u, u, 0} f

/-- Base-changed full-derived fixed tensor uses the actual extended projective complex. -/
def baseChangedTensor (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} S) := by
  letI := extended_uniform_isKFlat f P d
  exact localizedTensorLeft ((extension f).obj P)

/-- The full-derived coefficient projection formula is earned from actual tensor totals
and native localization. It applies to every unbounded target-ring coefficient object. -/
def derivedProjectionFormula (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    baseChangedTensor f P d ⋙ derivedRestriction f ≅
      derivedRestriction f ⋙ boundedProjectiveLocalizedTensor P d := by
  letI := boundedProjective_uniform_isKFlat P d
  letI := extended_uniform_isKFlat f P d
  let A := tensorTotalLeft ((extension f).obj P) ⋙ restriction f ⋙ DerivedCategory.Q
  let B := restriction f ⋙ tensorTotalLeft P ⋙ DerivedCategory.Q
  let FA := localizedTensorLeft ((extension f).obj P) ⋙ derivedRestriction f
  let FB := derivedRestriction f ⋙ localizedTensorLeft P
  letI : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{u} S))
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)) A FA :=
    ⟨Functor.isoWhiskerRight (localizedTensorComputation ((extension f).obj P))
        (derivedRestriction f) ≪≫
      Functor.isoWhiskerLeft (tensorTotalLeft ((extension f).obj P))
        (derivedRestrictionComputation f)⟩
  letI : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{u} S))
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)) B FB :=
    ⟨Functor.isoWhiskerRight (derivedRestrictionComputation f) (localizedTensorLeft P) ≪≫
      Functor.isoWhiskerLeft (restriction f) (localizedTensorComputation P)⟩
  exact Localization.liftNatIso (DerivedCategory.Q (C := ModuleCat.{u} S))
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)) A B FA FB
    (Functor.isoWhiskerRight (restrictionTensorNatIso f P) DerivedCategory.Q)

/-- Every actual derived coefficient morphism commutes with nonflat scalar base change. -/
theorem derivedProjectionFormula_naturality (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)]
    {X Y : DerivedCategory (ModuleCat.{u} S)} (g : X ⟶ Y) :
    (baseChangedTensor f P d ⋙ derivedRestriction f).map g ≫
        (derivedProjectionFormula f P d).hom.app Y =
      (derivedProjectionFormula f P d).hom.app X ≫
        (derivedRestriction f ⋙ boundedProjectiveLocalizedTensor P d).map g :=
  (derivedProjectionFormula f P d).hom.naturality g

/-- The coefficient-unit readout identifies restriction of the actual extended projective
complex with original derived tensor against the restricted target scalar unit. This computes
derived scalar extension and does not replace it with ordinary extension of its homology. -/
def extendedProjectiveDerivedUnitIso (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    (derivedRestriction f).obj (DerivedCategory.Q.obj ((extension f).obj P)) ≅
      (boundedProjectiveLocalizedTensor P d).obj
        (DerivedCategory.Q.obj ((restriction f).obj (𝟙_ (Complex S)))) := by
  letI := boundedProjective_uniform_isKFlat P d
  letI := extended_uniform_isKFlat f P d
  exact (derivedRestriction f).mapIso
      (localizedTensorCoefficientUnitIso ((extension f).obj P)).symm ≪≫
    (derivedProjectionFormula f P d).app (DerivedCategory.Q.obj (𝟙_ (Complex S))) ≪≫
    (localizedTensorLeft P).mapIso ((derivedRestrictionComputation f).app (𝟙_ (Complex S)))

end ModuleCat.DerivedTensor.BaseChange
