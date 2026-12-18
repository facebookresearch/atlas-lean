/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionNaturality

/-!
# Original endpoint and middle maps of mixed-resolution products

Actual endpoint complex maps commute with the mixed cohomology product.
At the middle object, compatible projective and injective comparison
maps over the same original arrow can be moved between the two inputs.
The original augmentation equations earn the middle chain square.

The resulting mixed reader is natural with the actual intrinsic source
and coefficient Ext arrows. The original degree components and native
cohomology composition are retained, for arbitrary supplied models.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' Z Z' : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y)
  (Q : ProjectiveResolution Y) (J : InjectiveResolution Z)

/-- Every original source-complex map acts on the incoming mixed-product class. -/
theorem precompMap_mixedCohomologyComp (P' : ProjectiveResolution X')
    (φ : P'.cochainComplex ⟶ P.cochainComplex) (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    CohomologyClass.precompMap φ (mixedCohomologyComp P I Q J n m p h z z') =
      mixedCohomologyComp P' I Q J n m p h (CohomologyClass.precompMap φ z) z' := by
  change CohomologyClass.precompMap φ
    (CohomologyClass.comp z (mixedMiddleClass Q I J m z') (by exact_mod_cast h)) = _
  exact CohomologyClass.precompMap_compClass _ _ _ _

/-- Every original target-complex map acts on the outgoing mixed-product class. -/
theorem postcompMap_mixedCohomologyComp (K : InjectiveResolution Z')
    (ψ : J.cochainComplex ⟶ K.cochainComplex) (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    CohomologyClass.postcompMap ψ (mixedCohomologyComp P I Q J n m p h z z') =
      mixedCohomologyComp P I Q K n m p h z (CohomologyClass.postcompMap ψ z') := by
  change CohomologyClass.postcompMap ψ
    (CohomologyClass.comp z (mixedMiddleClass Q I J m z') (by exact_mod_cast h)) =
      CohomologyClass.comp z
        (mixedMiddleClass Q I K m (CohomologyClass.postcompMap ψ z')) (by exact_mod_cast h)
  rw [CohomologyClass.postcompMap_compClass, mixedMiddleClass_postcomp]

/-- An actual middle augmentation homotopy moves the original maps between both mixed inputs. -/
theorem mixedCohomologyComp_middle_of_homotopy_square (Q' : ProjectiveResolution Y')
    (I' : InjectiveResolution Y')
    (φ : Q.cochainComplex ⟶ Q'.cochainComplex)
    (ψ : I.cochainComplex ⟶ I'.cochainComplex)
    (hs : Homotopy ((Q.π' ≫ I.ι') ≫ ψ) (φ ≫ (Q'.π' ≫ I'.ι')))
    (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q'.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h z (CohomologyClass.precompMap φ z') =
      mixedCohomologyComp P I' Q' J n m p h (CohomologyClass.postcompMap ψ z) z' := by
  change CohomologyClass.comp z
    (mixedMiddleClass Q I J m (CohomologyClass.precompMap φ z')) (by exact_mod_cast h) =
      CohomologyClass.comp (CohomologyClass.postcompMap ψ z)
        (mixedMiddleClass Q' I' J m z') (by exact_mod_cast h)
  rw [mixedMiddleClass_precomp_homotopy_square Q I J m Q' I' φ ψ hs]
  exact (CohomologyClass.comp_postcompMap_precompMap ψ z
    (mixedMiddleClass Q' I' J m z') (by exact_mod_cast h)).symm

/-- Actual middle comparison maps over the same original arrow move between both mixed inputs. -/
theorem mixedCohomologyComp_middle (Q' : ProjectiveResolution Y')
    (I' : InjectiveResolution Y') (g : Y ⟶ Y')
    (φ : Q.cochainComplex ⟶ Q'.cochainComplex)
    (hφ : φ ≫ Q'.π' = Q.π' ≫ (singleFunctor C 0).map g)
    (ψ : I.cochainComplex ⟶ I'.cochainComplex)
    (hψ : I.ι' ≫ ψ = (singleFunctor C 0).map g ≫ I'.ι')
    (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q'.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedCohomologyComp P I Q J n m p h z (CohomologyClass.precompMap φ z') =
      mixedCohomologyComp P I' Q' J n m p h (CohomologyClass.postcompMap ψ z) z' := by
  have hs : (Q.π' ≫ I.ι') ≫ ψ = φ ≫ (Q'.π' ≫ I'.ι') := by
    rw [Category.assoc, hψ, ← Category.assoc, ← hφ, Category.assoc]
  exact mixedCohomologyComp_middle_of_homotopy_square P I Q J Q' I'
    φ ψ (Homotopy.ofEq hs) n m p h z z'

/-- Actual compatible endpoint maps retain the intrinsic Ext arrows of the original product. -/
theorem mixedCohomologyComp_endpoint_ext_read (P' : ProjectiveResolution X')
    (K : InjectiveResolution Z') (f : X' ⟶ X) (g : Z ⟶ Z')
    (φ : P'.cochainComplex ⟶ P.cochainComplex)
    (hφ : φ ≫ P.π' = P'.π' ≫ (singleFunctor C 0).map f)
    (ψ : J.cochainComplex ⟶ K.cochainComplex)
    (hψ : J.ι' ≫ ψ = (singleFunctor C 0).map g ≫ K.ι')
    (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedExtClass P' K p
      (CohomologyClass.postcompMap ψ
        (CohomologyClass.precompMap φ (mixedCohomologyComp P I Q J n m p h z z'))) =
      ((Ext.mk₀ f).comp
        ((mixedExtClass P I n z).comp (mixedExtClass Q J m z') h) (zero_add p)).comp
          (Ext.mk₀ g) (add_zero p) := by
  rw [mixedExtClass_precomp_postcomp P J p P' K f g φ hφ ψ hψ,
    mixedCohomologyComp_ext_read]

end CategoryTheory.ProjectiveResolution
