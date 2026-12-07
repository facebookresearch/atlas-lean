/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.ScalarWorlds

/-!
# Base change on independent original coefficient worlds

Native exact restriction along the scalar ring equivalences carries original target
coefficients into the common lifted scalar world, and carries the resulting source tensor
back into the original source scalar world. Thus the generic coefficient projection formula
has source the full original target derived category and target the full original source
derived category, retaining independent ring and coefficient universe parameters.

Every scalar view is a native exact restriction functor. No universe is silently reset, and
no flatness, output comparison isomorphism or extended ordinary augmentation QI is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.DerivedTensor.BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable [HasDerivedCategory (ModuleCat.{max u v w} R)]
  [HasDerivedCategory (ModuleCat.{max u v w} S)]
  [HasDerivedCategory (ModuleCat.{max u v w} (LiftedSource.{u, v, w} (R := R)))]
  [HasDerivedCategory (ModuleCat.{max u v w} (LiftedTarget.{u, v, w} (S := S)))]

/-- Actual exact scalar view from original target coefficients to the common native ring world. -/
abbrev targetDerivedLift :
    DerivedCategory (ModuleCat.{max u v w} S) ⥤
      DerivedCategory (ModuleCat.{max u v w} (LiftedTarget.{u, v, w} (S := S))) :=
  scalarDerivedRestriction.{max u v w, v, 0}
    (ULift.ringEquiv : LiftedTarget.{u, v, w} (S := S) ≃+* S).toRingHom

/-- Exact scalar view from the common source scalar world back to the original source ring. -/
abbrev sourceDerivedOriginal :
    DerivedCategory (ModuleCat.{max u v w} (LiftedSource.{u, v, w} (R := R))) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) :=
  scalarDerivedRestriction.{u, max u v w, 0}
    (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).symm.toRingHom

/-- Exact restriction through the genuine scalar-lift representation of f. -/
def genericDerivedRestriction (f : R →+* S) :
    DerivedCategory (ModuleCat.{max u v w} S) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) :=
  targetDerivedLift.{u, v, w} (S := S) ⋙
    derivedRestriction (commonScalarHom.{u, v, w} f) ⋙
      sourceDerivedOriginal.{u, v, w} (R := R)

/-- The base-changed tensor functor on original target coefficients, followed by actual
restriction to the original source world. The fixed complex is extended projectively. -/
def genericRestrictedBaseChangedTensor (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory (ModuleCat.{max u v w} S) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) :=
  targetDerivedLift.{u, v, w} (S := S) ⋙ liftedBaseChangedTensor.{u, v, w} f P d ⋙
    derivedRestriction (commonScalarHom.{u, v, w} f) ⋙
      sourceDerivedOriginal.{u, v, w} (R := R)

/-- Original fixed-projective tensor applied to the actual restricted target coefficients,
with all scalar/carrier views carried by native exact functors. -/
def genericTensorRestrictedCoefficients (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory (ModuleCat.{max u v w} S) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) :=
  targetDerivedLift.{u, v, w} (S := S) ⋙
    derivedRestriction (commonScalarHom.{u, v, w} f) ⋙
      liftedOriginalFixedTensor.{u, v, w} P d ⋙ sourceDerivedOriginal.{u, v, w} (R := R)

/-- The full-derived coefficient projection formula in the original independent worlds.
The isomorphism is transported from the earned common-world formula, not supplied as data. -/
def genericDerivedProjectionFormula (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    genericRestrictedBaseChangedTensor.{u, v, w} f P d ≅
      genericTensorRestrictedCoefficients.{u, v, w} f P d :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (targetDerivedLift.{u, v, w} (S := S))
      (liftedDerivedProjectionFormula.{u, v, w} f P d))
    (sourceDerivedOriginal.{u, v, w} (R := R))

/-- Every original derived target-coefficient morphism commutes with generic base change.
The coefficient objects may have arbitrary unbounded representatives. -/
theorem genericDerivedProjectionFormula_naturality (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)]
    {X Y : DerivedCategory (ModuleCat.{max u v w} S)} (g : X ⟶ Y) :
    (genericRestrictedBaseChangedTensor.{u, v, w} f P d).map g ≫
        (genericDerivedProjectionFormula.{u, v, w} f P d).hom.app Y =
      (genericDerivedProjectionFormula.{u, v, w} f P d).hom.app X ≫
        (genericTensorRestrictedCoefficients.{u, v, w} f P d).map g :=
  (genericDerivedProjectionFormula.{u, v, w} f P d).hom.naturality g

end ModuleCat.DerivedTensor.BaseChange
