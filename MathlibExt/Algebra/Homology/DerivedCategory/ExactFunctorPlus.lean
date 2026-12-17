/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Exact functors on bounded-below derived categories

Let `F : C ⥤ D` be additive and preserve finite limits and finite colimits between
abelian categories. Its induced derived functor preserves cohomological lower and
upper bounds and restricts to the bounded-below derived category. This restriction
commutes naturally with homology and with the single-object functors in every
integer degree.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor preserves the original cohomological lower bound. -/
theorem mapDerivedCategory_obj_isGE (K : DerivedCategory C) (a : ℤ) [K.IsGE a] :
    (F.mapDerivedCategory.obj K).IsGE a := by
  rw [DerivedCategory.isGE_iff]
  intro n hn
  exact (F.map_isZero (K.isZero_of_isGE a n hn)).of_iso
    ((F.mapDerivedCategoryHomologyIso n).app K)

/-- An exact functor also preserves the original cohomological upper bound. -/
theorem mapDerivedCategory_obj_isLE (K : DerivedCategory C) (a : ℤ) [K.IsLE a] :
    (F.mapDerivedCategory.obj K).IsLE a := by
  rw [DerivedCategory.isLE_iff]
  intro n hn
  exact (F.map_isZero (K.isZero_of_isLE a n hn)).of_iso
    ((F.mapDerivedCategoryHomologyIso n).app K)

/-- The actual native derived image, lifted using its earned lower bound. -/
def mapDerivedCategoryPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  DerivedCategory.TStructure.t.plus.lift
    (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory) (fun K => by
      obtain ⟨a, hK⟩ := K.property
      letI : K.obj.IsGE a := hK
      exact ⟨a, F.mapDerivedCategory_obj_isGE K.obj a⟩)

/-- Forgetting the bounded restriction gives exactly the original native derived functor. -/
def mapDerivedCategoryPlusCompιIso :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory := Iso.refl _

theorem mapDerivedCategoryPlus_obj_isGE (K : DerivedCategory.Plus C)
    (a : ℤ) [K.IsGE a] : (F.mapDerivedCategoryPlus.obj K).IsGE a := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  exact F.mapDerivedCategory_obj_isGE (DerivedCategory.Plus.ι.obj K) a

theorem mapDerivedCategoryPlus_obj_isLE (K : DerivedCategory.Plus C)
    (a : ℤ) [K.IsLE a] : (F.mapDerivedCategoryPlus.obj K).IsLE a := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
  exact F.mapDerivedCategory_obj_isLE (DerivedCategory.Plus.ι.obj K) a

/-- The bounded cohomology comparison is the same earned native comparison. -/
def mapDerivedCategoryPlusHomologyIso (n : ℤ) :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  (Functor.associator F.mapDerivedCategoryPlus DerivedCategory.Plus.ι
    (DerivedCategory.homologyFunctor D n)).symm ≪≫
  isoWhiskerRight F.mapDerivedCategoryPlusCompιIso (DerivedCategory.homologyFunctor D n) ≪≫
  Functor.associator DerivedCategory.Plus.ι F.mapDerivedCategory
    (DerivedCategory.homologyFunctor D n) ≪≫
  isoWhiskerLeft DerivedCategory.Plus.ι (F.mapDerivedCategoryHomologyIso n) ≪≫
  (Functor.associator DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor C n) F).symm

/-- The actual single-object comparison in the bounded full subcategory. -/
def mapDerivedCategoryPlusSingleFunctor (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ⋙ F.mapDerivedCategoryPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D n := by
  let A : C ⥤ DerivedCategory.Plus D :=
    DerivedCategory.Plus.singleFunctor C n ⋙ F.mapDerivedCategoryPlus
  let B : C ⥤ DerivedCategory.Plus D := F ⋙ DerivedCategory.Plus.singleFunctor D n
  let e : A ⋙ (DerivedCategory.Plus.ι (C := D)) ≅
      B ⋙ (DerivedCategory.Plus.ι (C := D)) :=
    Functor.associator (DerivedCategory.Plus.singleFunctor C n)
        F.mapDerivedCategoryPlus (DerivedCategory.Plus.ι (C := D)) ≪≫
      isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C n) F.mapDerivedCategoryPlusCompιIso ≪≫
      (Functor.associator (DerivedCategory.Plus.singleFunctor C n)
        (DerivedCategory.Plus.ι (C := C)) F.mapDerivedCategory).symm ≪≫
      isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C n) F.mapDerivedCategory ≪≫
      F.mapDerivedCategorySingleFunctor n ≪≫
      (isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorιIso D n)).symm ≪≫
      (Functor.associator F (DerivedCategory.Plus.singleFunctor D n)
        (DerivedCategory.Plus.ι (C := D))).symm
  exact NatIso.ofComponents
    (fun X => (DerivedCategory.Plus.ι (C := D)).preimageIso
      (X := A.obj X) (Y := B.obj X) (e.app X)) (by
    intro X Y f
    apply (DerivedCategory.Plus.ι (C := D)).map_injective
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
    exact e.hom.naturality f)

end CategoryTheory.Functor
