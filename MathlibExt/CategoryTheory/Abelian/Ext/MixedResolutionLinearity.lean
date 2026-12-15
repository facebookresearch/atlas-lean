/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionComposition
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyPrecompLinear

/-!
# Ground-scalar linearity of actual mixed Ext readers and products

For a category linear over a commutative ground ring, the actual
augmentation inverse on mixed cohomology retains its original scalar
action. The native projective Ext equivalence therefore makes the
mixed reader linear. The unique middle lift is linear as well, so
the native mixed cohomology product is linear in both inputs.

These are the existing scalar actions on native cohomology and Ext.
Supplied models and explicit HasExt are retained; no derived or
enough-object premise or replacement functor is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe r u v w

variable (R : Type r) [CommRing R] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear R C] [HasExt.{w} C] {X Y Z : C} (P : ProjectiveResolution X)
  (I : InjectiveResolution Y) (Q : ProjectiveResolution Y) (J : InjectiveResolution Z)

/-- The actual mixed reader retains the original native cohomology scalar action. -/
theorem mixedExtClass_smul (n : ℕ) (r : R)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P I n (r • z) = r • mixedExtClass P I n z := by
  let x := P.extEquivCohomologyClass (mixedExtClass P I n z)
  have hz : CohomologyClass.postcompMap I.ι' x = z :=
    mixedExtClass_projective_read P I n z
  rw [← hz, ← CohomologyClass.postcompMap_smul R I.ι' r x,
    mixedExtClass_projective_augmentation, mixedExtClass_projective_augmentation,
    extEquivCohomologyClass_symm_smul]

/-- The original mixed reader as a native linear map over the supplied ground ring. -/
def mixedExtClassLinearMap (n : ℕ) :
    CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) →ₗ[R] Ext.{w} X Y n where
  toFun := mixedExtClass P I n
  map_add' := (mixedExtClass P I n).map_add
  map_smul' := mixedExtClass_smul R P I n

/-- The unique original middle class retains its native ground-scalar action. -/
theorem mixedMiddleClass_smul (Q : ProjectiveResolution Y) (I : InjectiveResolution Y)
    (J : InjectiveResolution Z) (m : ℕ) (r : R)
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedMiddleClass Q I J m (r • z) = r • mixedMiddleClass Q I J m z := by
  apply (CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).injective
  rw [mixedMiddleClass_augmentation, CohomologyClass.precompMap_smul,
    mixedMiddleClass_augmentation]

/-- The native mixed product is linear in its original incoming class. -/
theorem smul_mixedCohomologyComp (n m p : ℕ) (h : n + m = p) (r : R)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h (r • z) z' =
      r • mixedCohomologyComp P I Q J n m p h z z' := by
  change CohomologyClass.comp (r • z) (mixedMiddleClass Q I J m z') (by exact_mod_cast h) = _
  exact CohomologyClass.smul_comp R r z (mixedMiddleClass Q I J m z') (by exact_mod_cast h)

/-- The native mixed product is linear in its original outgoing class. -/
theorem mixedCohomologyComp_smul (n m p : ℕ) (h : n + m = p) (r : R)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h z (r • z') =
      r • mixedCohomologyComp P I Q J n m p h z z' := by
  change CohomologyClass.comp z (mixedMiddleClass Q I J m (r • z')) (by exact_mod_cast h) = _
  rw [mixedMiddleClass_smul]
  exact CohomologyClass.comp_smul R r z (mixedMiddleClass Q I J m z') (by exact_mod_cast h)

end CategoryTheory.ProjectiveResolution
