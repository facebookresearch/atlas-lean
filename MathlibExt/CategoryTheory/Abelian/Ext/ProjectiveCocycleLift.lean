/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.LocalizedComposition
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Actual cocycle lifts to a projective resolution

A cocycle from a projective resolution of X to Y[0] has a representative
with values in any projective resolution of Y. The lift is required to
represent the original cocycle after the actual augmentation, up to a
coboundary. K-projectivity proves existence and uniqueness of its class.

Source maps and morphisms of middle resolutions carry these actual lifts
to actual lifts. No product comparison or global replacement datum is an
input. All integer degrees are allowed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CochainComplex HomComplex

universe v u

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y X' Y' : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) {n : ℤ}

/-- Lift a cohomology class through the actual middle-resolution augmentation. -/
def cohomologyLift (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) n) :
    CohomologyClass P.cochainComplex Q.cochainComplex n :=
  (CohomologyClass.postcompEquivOfQuasiIso Q.π' n).symm x

/-- The lifted class represents exactly the original class after augmentation. -/
@[simp]
theorem cohomologyLift_postcomp
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) n) :
    (P.cohomologyLift Q x).postcomp Q.π' = x :=
  CohomologyClass.postcompEquivOfQuasiIso_symm_postcomp Q.π' n x

/-- Every actual representative with the required augmented class has the canonical lift class. -/
theorem cohomologyLift_unique
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) n)
    (z : CohomologyClass P.cochainComplex Q.cochainComplex n)
    (hz : z.postcomp Q.π' = x) : z = P.cohomologyLift Q x := by
  apply (CohomologyClass.postcompEquivOfQuasiIso Q.π' n).injective
  change z.postcomp Q.π' = (P.cohomologyLift Q x).postcomp Q.π'
  rw [cohomologyLift_postcomp, hz]

/-- A genuine cocycle representative of a lift through a middle projective resolution. -/
structure CocycleLift
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) n) where
  /-- The actual cocycle into the chosen middle resolution. -/
  cocycle : Cocycle P.cochainComplex Q.cochainComplex n
  /-- Augmentation gives the original class, allowing an actual coboundary difference. -/
  augmentation_class : CohomologyClass.mk (cocycle.postcomp Q.π') = CohomologyClass.mk x

/-- K-projectivity supplies an actual cocycle lift, with no desired product law in its input. -/
def chooseCocycleLift
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) n) : P.CocycleLift Q x := by
  let z := P.cohomologyLift Q (CohomologyClass.mk x)
  let f := Classical.choose (CohomologyClass.mk_surjective z)
  have hf := Classical.choose_spec (CohomologyClass.mk_surjective z)
  exact
    { cocycle := f
      augmentation_class := by
        rw [← CohomologyClass.postcomp_mk, hf]
        exact P.cohomologyLift_postcomp Q (CohomologyClass.mk x) }

namespace CocycleLift

variable {P Q}
  {x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) n}

/-- The class of any actual lift is the canonical inverse-augmentation class. -/
theorem class_eq_cohomologyLift (f : P.CocycleLift Q x) :
    CohomologyClass.mk f.cocycle = P.cohomologyLift Q (CohomologyClass.mk x) := by
  apply P.cohomologyLift_unique Q
  rw [CohomologyClass.postcomp_mk]
  exact f.augmentation_class

/-- Two lifts differ by a coboundary, rather than by an assumed product equality. -/
theorem class_eq (f g : P.CocycleLift Q x) :
    CohomologyClass.mk f.cocycle = CohomologyClass.mk g.cocycle :=
  (f.class_eq_cohomologyLift).trans g.class_eq_cohomologyLift.symm

/-- An actual map on the source complexes carries a lift to a lift. -/
def precomp (f : P.CocycleLift Q x) (P' : ProjectiveResolution X')
    (a : P'.cochainComplex ⟶ P.cochainComplex) :
    P'.CocycleLift Q (x.precomp a) where
  cocycle := f.cocycle.precomp a
  augmentation_class := by
    rw [← CohomologyClass.postcomp_mk, ← CohomologyClass.precomp_mk,
      CohomologyClass.postcomp_precomp, CohomologyClass.postcomp_mk,
      f.augmentation_class, CohomologyClass.precomp_mk]

/-- A morphism of middle resolutions carries a lift to the new coefficient object. -/
def postcomp (f : P.CocycleLift Q x) {Q' : ProjectiveResolution Y'} {g : Y ⟶ Y'}
    (a : Hom Q Q' g) :
    P.CocycleLift Q' (x.postcomp ((singleFunctor C 0).map g)) where
  cocycle := f.cocycle.postcomp a.hom'
  augmentation_class := by
    rw [← CohomologyClass.postcomp_mk, ← CohomologyClass.postcomp_mk,
      CohomologyClass.postcomp_postcomp, a.hom'_comp_π',
      ← CohomologyClass.postcomp_postcomp, CohomologyClass.postcomp_mk,
      f.augmentation_class, CohomologyClass.postcomp_mk]

end CocycleLift

/-- Canonical lift classes commute with an actual source-complex map. -/
theorem cohomologyLift_precomp
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) n)
    (P' : ProjectiveResolution X') (a : P'.cochainComplex ⟶ P.cochainComplex) :
    P'.cohomologyLift Q (x.precomp a) = (P.cohomologyLift Q x).precomp a := by
  apply (CohomologyClass.postcompEquivOfQuasiIso Q.π' n).injective
  change (P'.cohomologyLift Q (x.precomp a)).postcomp Q.π' =
    ((P.cohomologyLift Q x).precomp a).postcomp Q.π'
  rw [cohomologyLift_postcomp, CohomologyClass.postcomp_precomp, cohomologyLift_postcomp]

/-- Canonical lift classes commute with the native augmented middle-resolution map. -/
theorem cohomologyLift_postcomp_resolution
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) n)
    {Q' : ProjectiveResolution Y'} {g : Y ⟶ Y'} (a : Hom Q Q' g) :
    P.cohomologyLift Q' (x.postcomp ((singleFunctor C 0).map g)) =
      (P.cohomologyLift Q x).postcomp a.hom' := by
  apply (CohomologyClass.postcompEquivOfQuasiIso Q'.π' n).injective
  change (P.cohomologyLift Q' (x.postcomp ((singleFunctor C 0).map g))).postcomp Q'.π' =
    ((P.cohomologyLift Q x).postcomp a.hom').postcomp Q'.π'
  rw [cohomologyLift_postcomp, CohomologyClass.postcomp_postcomp, a.hom'_comp_π',
    ← CohomologyClass.postcomp_postcomp, cohomologyLift_postcomp]

end CategoryTheory.ProjectiveResolution
