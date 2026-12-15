/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionMiddleClass

/-!
# Native cohomology products of arbitrary supplied mixed-resolution classes

For an incoming class from P to I and an outgoing class from Q to J,
the actual middle augmentation Q.π′≫I.ι′ uniquely lifts the outgoing
class to one from I to J. Native cohomology composition then gives
the product class from P to J. The operation is additive in both inputs.

Its original mixed Ext reader is exactly the native Yoneda product.
The proof uses the actual injective augmentation chart and the existing
injective-model product law. Original degree components and native shift
signs are retained, with no inverse chain map or expected product premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y)
  (Q : ProjectiveResolution Y) (J : InjectiveResolution Z)

/-- Native composition through the actual lifted middle class, additive in the outgoing input. -/
def mixedCohomologyComp (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ) →+
      CohomologyClass P.cochainComplex J.cochainComplex (p : ℤ) :=
  (CohomologyClass.compHom z (by exact_mod_cast h)).comp (mixedMiddleClass Q I J m)

/-- An actual original middle class retains its native cohomology product. -/
theorem mixedCohomologyComp_of_middle (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (u : CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h z
      (CohomologyClass.precompMap (Q.π' ≫ I.ι') u) =
        CohomologyClass.comp z u (by exact_mod_cast h) := by
  change CohomologyClass.comp z
    (mixedMiddleClass Q I J m (CohomologyClass.precompMap (Q.π' ≫ I.ι') u))
      (by exact_mod_cast h) = _
  rw [mixedMiddleClass_precomp]

/-- Zero incoming class has zero actual mixed cohomology product. -/
theorem zero_mixedCohomologyComp (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h 0 z = 0 := by
  change CohomologyClass.comp 0 (mixedMiddleClass Q I J m z) (by exact_mod_cast h) = 0
  exact CohomologyClass.zero_comp _ _

/-- Native mixed composition is additive in the original incoming class. -/
theorem add_mixedCohomologyComp (n m p : ℕ) (h : n + m = p)
    (x x' : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h (x + x') z =
      mixedCohomologyComp P I Q J n m p h x z +
        mixedCohomologyComp P I Q J n m p h x' z := by
  change CohomologyClass.comp (x + x') (mixedMiddleClass Q I J m z) (by exact_mod_cast h) = _
  exact CohomologyClass.add_comp _ _ _ _

/-- The original incoming negative class retains its native mixed-product sign. -/
theorem neg_mixedCohomologyComp (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h (-x) z =
      -mixedCohomologyComp P I Q J n m p h x z := by
  change CohomologyClass.comp (-x) (mixedMiddleClass Q I J m z) (by exact_mod_cast h) = _
  exact CohomologyClass.neg_comp _ _ _

/-- Actual mixed products have exactly the native Yoneda reader of both original classes. -/
theorem mixedCohomologyComp_ext_read (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedExtClass P J p (mixedCohomologyComp P I Q J n m p h z z') =
      (mixedExtClass P I n z).comp (mixedExtClass Q J m z') h := by
  let u := mixedMiddleClass Q I J m z'
  let y := I.extEquivCohomologyClass (mixedExtClass P I n z)
  have hz : CohomologyClass.precompMap P.π' y = z :=
    mixedExtClass_injective_read P I n z
  change mixedExtClass P J p (CohomologyClass.comp z u (by exact_mod_cast h)) = _
  rw [mixedMiddleClass_ext_read Q I J m z']
  change mixedExtClass P J p (CohomologyClass.comp z u (by exact_mod_cast h)) =
    (mixedExtClass P I n z).comp (InjectiveResolution.modelExtClass I J m u) h
  rw [← hz, ← CohomologyClass.precompMap_compClass,
    mixedExtClass_injective_augmentation, mixedExtClass_injective_augmentation]
  exact (InjectiveResolution.single_comp_modelExtClass I J n m p h y u).symm

end CategoryTheory.ProjectiveResolution
