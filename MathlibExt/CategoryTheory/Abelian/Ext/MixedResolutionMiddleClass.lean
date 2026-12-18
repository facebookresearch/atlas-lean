/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionClass
public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCohomologyComposition
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyHomotopyMaps

/-!
# The actual middle class for composition of mixed resolutions

The actual map Q.π′≫I.ι′ goes from a supplied projective model of Y
to a supplied injective model of Y. Precomposition by this map is
bijective on cohomology into the supplied K-injective target J.
Every class from Q to J therefore has a unique original middle class
from I to J. This is an additive lift of actual cohomology classes;
an inverse chain map is not assumed or constructed.

Original target maps and commuting source/middle chain squares retain
this lift. Its native Ext reader is the existing injective-model reader.
Only the supplied models, Abelian C and explicit HasExt are required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {Y Y' Z Z' : C} (Q : ProjectiveResolution Y) (I : InjectiveResolution Y)
  (J : InjectiveResolution Z) (m : ℕ)

private def originalMiddleClass
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ) :=
  Classical.choose ((CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).surjective z)

private theorem originalMiddleClass_augmentation
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    CohomologyClass.precompMap (Q.π' ≫ I.ι') (originalMiddleClass Q I J m z) = z :=
  Classical.choose_spec ((CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).surjective z)

private theorem originalMiddleClass_zero : originalMiddleClass Q I J m 0 = 0 := by
  apply (CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).injective
  rw [originalMiddleClass_augmentation, map_zero]

private theorem originalMiddleClass_add
    (z z' : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    originalMiddleClass Q I J m (z + z') =
      originalMiddleClass Q I J m z + originalMiddleClass Q I J m z' := by
  apply (CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).injective
  rw [originalMiddleClass_augmentation, map_add,
    originalMiddleClass_augmentation, originalMiddleClass_augmentation]

/-- The actual additive middle class lifted through the original mixed augmentation. -/
def mixedMiddleClass :
    CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ) →+
      CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ) := by
  refine
    { toFun := fun z => Classical.choose
        ((CohomologyClass.precompMap_bijective_of_isKInjective
          (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).surjective z)
      map_zero' := ?_
      map_add' := ?_ }
  · exact originalMiddleClass_zero Q I J m
  · intro z z'
    exact originalMiddleClass_add Q I J m z z'

/-- The original middle augmentation reads back the given outgoing mixed class. -/
theorem mixedMiddleClass_augmentation
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    CohomologyClass.precompMap (Q.π' ≫ I.ι') (mixedMiddleClass Q I J m z) = z := by
  change CohomologyClass.precompMap (Q.π' ≫ I.ι') (originalMiddleClass Q I J m z) = z
  exact originalMiddleClass_augmentation Q I J m z

/-- An actual middle cohomology lift is uniquely the one supplied by the mixed augmentation. -/
theorem mixedMiddleClass_unique
    (u : CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ))
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ))
    (hu : CohomologyClass.precompMap (Q.π' ≫ I.ι') u = z) :
    mixedMiddleClass Q I J m z = u := by
  apply (CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).injective
  rw [mixedMiddleClass_augmentation, hu]

/-- Precomposition of an actual original middle class is read without alteration. -/
theorem mixedMiddleClass_precomp
    (u : CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedMiddleClass Q I J m (CohomologyClass.precompMap (Q.π' ≫ I.ι') u) = u :=
  mixedMiddleClass_unique Q I J m u _ rfl

/-- Every original target-complex map retains the actual middle-class lift. -/
theorem mixedMiddleClass_postcomp (K : InjectiveResolution Z')
    (ψ : J.cochainComplex ⟶ K.cochainComplex)
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedMiddleClass Q I K m (CohomologyClass.postcompMap ψ z) =
      CohomologyClass.postcompMap ψ (mixedMiddleClass Q I J m z) := by
  apply (CohomologyClass.precompMap_bijective_of_isKInjective
    (G := K.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).injective
  have hc := congrArg (fun t :
      CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ) →+
        CohomologyClass Q.cochainComplex K.cochainComplex (m : ℤ) =>
          t (mixedMiddleClass Q I J m z))
    (CohomologyClass.precompMap_postcompMap (Q.π' ≫ I.ι') ψ)
  simp only [AddMonoidHom.comp_apply] at hc
  rw [mixedMiddleClass_augmentation, ← hc, mixedMiddleClass_augmentation]

/-- An actual source/middle augmentation homotopy retains the original middle class. -/
theorem mixedMiddleClass_precomp_homotopy_square (Q' : ProjectiveResolution Y')
    (I' : InjectiveResolution Y') (φ : Q.cochainComplex ⟶ Q'.cochainComplex)
    (ψ : I.cochainComplex ⟶ I'.cochainComplex)
    (h : Homotopy ((Q.π' ≫ I.ι') ≫ ψ) (φ ≫ (Q'.π' ≫ I'.ι')))
    (z : CohomologyClass Q'.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedMiddleClass Q I J m (CohomologyClass.precompMap φ z) =
      CohomologyClass.precompMap ψ (mixedMiddleClass Q' I' J m z) := by
  apply (CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) (m : ℤ) (Q.π' ≫ I.ι')).injective
  let u := mixedMiddleClass Q' I' J m z
  have hc := congrArg (fun t :
      CohomologyClass I'.cochainComplex J.cochainComplex (m : ℤ) →+
        CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ) => t u)
    (CohomologyClass.precompMap_comp (Q.π' ≫ I.ι') ψ)
  have hd := congrArg (fun t :
      CohomologyClass I'.cochainComplex J.cochainComplex (m : ℤ) →+
        CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ) => t u)
    (CohomologyClass.precompMap_comp φ (Q'.π' ≫ I'.ι'))
  simp only [AddMonoidHom.comp_apply] at hc hd
  rw [mixedMiddleClass_augmentation, hc, CohomologyClass.precompMap_eq_of_homotopy h u, ← hd]
  change CohomologyClass.precompMap φ z =
    CohomologyClass.precompMap φ
      (CohomologyClass.precompMap (Q'.π' ≫ I'.ι') (mixedMiddleClass Q' I' J m z))
  rw [mixedMiddleClass_augmentation]

/-- An actual commuting source/middle chain square retains the same original middle class. -/
theorem mixedMiddleClass_precomp_square (Q' : ProjectiveResolution Y')
    (I' : InjectiveResolution Y') (φ : Q.cochainComplex ⟶ Q'.cochainComplex)
    (ψ : I.cochainComplex ⟶ I'.cochainComplex)
    (h : (Q.π' ≫ I.ι') ≫ ψ = φ ≫ (Q'.π' ≫ I'.ι'))
    (z : CohomologyClass Q'.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedMiddleClass Q I J m (CohomologyClass.precompMap φ z) =
      CohomologyClass.precompMap ψ (mixedMiddleClass Q' I' J m z) :=
  mixedMiddleClass_precomp_homotopy_square Q I J m Q' I' φ ψ (Homotopy.ofEq h) z

/-- The outgoing mixed class has the original native injective-model Ext reader. -/
theorem mixedMiddleClass_ext_read
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ)) :
    mixedExtClass Q J m z =
      InjectiveResolution.modelExtClass I J m (mixedMiddleClass Q I J m z) := by
  let u := mixedMiddleClass Q I J m z
  have hc := congrArg (fun t :
      CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ) →+
        CohomologyClass Q.cochainComplex J.cochainComplex (m : ℤ) => t u)
    (CohomologyClass.precompMap_comp Q.π' I.ι')
  simp only [AddMonoidHom.comp_apply] at hc
  have hz : CohomologyClass.precompMap Q.π' (CohomologyClass.precompMap I.ι' u) = z :=
    hc.trans (mixedMiddleClass_augmentation Q I J m z)
  change mixedExtClass Q J m z =
    J.extEquivCohomologyClass.symm (CohomologyClass.precompMap I.ι' u)
  rw [← hz, mixedExtClass_injective_augmentation]

end CategoryTheory.ProjectiveResolution
