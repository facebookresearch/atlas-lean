/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionModelNaturality

/-!
# Actual source, coefficient and middle-model maps of Ext cohomology products

Native compatible source and coefficient lifts act on the endpoints of
the original cohomology composition. An actual map of the middle model
can be moved between its two original cohomology inputs. The existing
native Ext reader retains each product in every degree.

These are properties of the actual cochain and augmentation maps; no
prescribed Ext-product equality or degree-only sign is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {X X' Y Y' Z Z' : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  (T : ProjectiveResolution Z)

/-- An actual source lift acts on the first original cohomology input of the Ext product. -/
theorem modelExtClass_comp_source (P' : ProjectiveResolution X') {f : X' ⟶ X}
    (φ : Hom P' P f) (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ))
    (y : CohomologyClass Q.cochainComplex T.cochainComplex (m : ℤ)) :
    (modelExtClass P' Q n (CohomologyClass.precompMap φ.hom' x)).comp
        (modelExtClass Q T m y) h =
      (Ext.mk₀ f).comp
        (modelExtClass P T p (CohomologyClass.comp x y (by exact_mod_cast h))) (zero_add p) := by
  rw [modelExtClass_comp, ← CohomologyClass.precompMap_compClass, modelExtClass_precomp]

/-- An actual coefficient lift acts on the last original cohomology input of the Ext product. -/
theorem modelExtClass_comp_coefficient (T' : ProjectiveResolution Z') {g : Z ⟶ Z'}
    (ψ : Hom T T' g) (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ))
    (y : CohomologyClass Q.cochainComplex T.cochainComplex (m : ℤ)) :
    (modelExtClass P Q n x).comp
        (modelExtClass Q T' m (CohomologyClass.postcompMap ψ.hom' y)) h =
      (modelExtClass P T p (CohomologyClass.comp x y (by exact_mod_cast h))).comp
        (Ext.mk₀ g) (add_zero p) := by
  rw [modelExtClass_comp, ← CohomologyClass.postcompMap_compClass, modelExtClass_postcomp]

/-- The actual map of the middle projective model can be moved between the original inputs. -/
theorem modelExtClass_comp_middle (Q' : ProjectiveResolution Y') {f : Y ⟶ Y'}
    (ψ : Hom Q Q' f) (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ))
    (y : CohomologyClass Q'.cochainComplex T.cochainComplex (m : ℤ)) :
    (modelExtClass P Q' n (CohomologyClass.postcompMap ψ.hom' x)).comp
        (modelExtClass Q' T m y) h =
      (modelExtClass P Q n x).comp
        (modelExtClass Q T m (CohomologyClass.precompMap ψ.hom' y)) h := by
  rw [modelExtClass_comp, modelExtClass_comp, CohomologyClass.comp_postcompMap_precompMap]

/-- Actual equal original cocycle classes give equal native model Ext products. -/
theorem modelExtClass_comp_eq_of_mk_eq (n m p : ℕ) (h : n + m = p)
    (x x' : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ))
    (y y' : Cocycle Q.cochainComplex T.cochainComplex (m : ℤ))
    (hx : CohomologyClass.mk x = CohomologyClass.mk x')
    (hy : CohomologyClass.mk y = CohomologyClass.mk y') :
    (modelExtClass P Q n (CohomologyClass.mk x)).comp
        (modelExtClass Q T m (CohomologyClass.mk y)) h =
      (modelExtClass P Q n (CohomologyClass.mk x')).comp
        (modelExtClass Q T m (CohomologyClass.mk y')) h := by
  rw [hx, hy]

end CategoryTheory.ProjectiveResolution
