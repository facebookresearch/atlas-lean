/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionModelNaturality
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCompositionLinear

/-!
# Additivity and ground-scalar linearity of the native model Ext reader

The actual coefficient augmentation followed by the existing inverse
projective cohomology equivalence is an additive map in every degree.
For a linear category it is linear over the original commutative ground ring.
Both maps retain the already defined model-class reader; no equivalence
or Ext functor is reconstructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe r u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ)

/-- The original model Ext class reader as an actual additive map. -/
def modelExtClassAddHom : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) →+
    Ext X Y n where
  toFun := modelExtClass P Q n
  map_zero' := by
    simp only [modelExtClass, map_zero, extEquivCohomologyClass_symm_zero]
  map_add' x y := by
    simp only [modelExtClass, map_add, extEquivCohomologyClass_symm_add]

@[simp]
theorem modelExtClass_zero : modelExtClass P Q n 0 = 0 := (modelExtClassAddHom P Q n).map_zero

theorem modelExtClass_add (x y : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q n (x + y) = modelExtClass P Q n x + modelExtClass P Q n y :=
  (modelExtClassAddHom P Q n).map_add x y

theorem modelExtClass_neg (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q n (-x) = -modelExtClass P Q n x := (modelExtClassAddHom P Q n).map_neg x

theorem modelExtClass_sub (x y : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q n (x - y) = modelExtClass P Q n x - modelExtClass P Q n y :=
  (modelExtClassAddHom P Q n).map_sub x y

variable (R : Type r) [CommRing R] [Linear R C]

/-- The native model reader retains the original ground-scalar action. -/
theorem modelExtClass_smul (r : R) (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q n (r • x) = r • modelExtClass P Q n x := by
  simp only [modelExtClass, CohomologyClass.postcompMap_smul R,
    extEquivCohomologyClass_symm_smul]

/-- The same actual native model reader as a ground-linear map. -/
def modelExtClassLinearMap : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) →ₗ[R]
    Ext X Y n where
  toFun := modelExtClass P Q n
  map_add' := modelExtClass_add P Q n
  map_smul' := modelExtClass_smul P Q n R

end CategoryTheory.ProjectiveResolution
