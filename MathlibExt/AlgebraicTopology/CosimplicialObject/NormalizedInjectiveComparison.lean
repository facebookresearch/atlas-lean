/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.NormalizedInjectiveResolution
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Actual cosimplicial maps and normalized injective-resolution comparison

A coaugmented cosimplicial map gives its literal normalized cochain map. The original point
map and normalized coaugmentation satisfy their comparison square. For the injective
resolutions earned from raw injectivity and after-functor extra codegeneracies, native
uniqueness of injective descents compares that literal map with the chosen native descent.
The chosen extra codegeneracies need not commute with the given map.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology

universe uC vC uD vD

namespace AlgebraicTopology.NormalizedCoaugmentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The actual normalized coaugmentation is natural in coaugmented cosimplicial maps. -/
@[reassoc]
theorem naturality {P Q : CosimplicialObject.Augmented C} (f : P ⟶ Q) :
    coaugmentation P ≫ (normalizedCofaceMapComplex C).map f.right =
      (CochainComplex.single₀ C).map f.left ≫ coaugmentation Q := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    coaugmentation_f_zero]
  have h := congrArg
    (fun g : (alternatingCofaceMapComplex C).obj P.right ⟶
      (normalizedCofaceMapComplex C).obj Q.right => g.f 0)
    ((normalizedCofaceMapProjection C).naturality f.right)
  have h0 : ((normalizedCofaceMapProjection C).app P.right).f 0 ≫
      ((normalizedCofaceMapComplex C).map f.right).f 0 =
    f.right.app (SimplexCategory.mk 0) ≫
      ((normalizedCofaceMapProjection C).app Q.right).f 0 := by
    simpa only [HomologicalComplex.comp_f, alternatingCofaceMapComplex,
      AlternatingCofaceMapComplex.map] using h.symm
  have hw : f.left ≫ Q.hom.app (SimplexCategory.mk 0) =
      P.hom.app (SimplexCategory.mk 0) ≫ f.right.app (SimplexCategory.mk 0) :=
    CosimplicialObject.Augmented.w_app (η := f) (n := SimplexCategory.mk 0)
  calc
    _ = P.hom.app (SimplexCategory.mk 0) ≫
        (((normalizedCofaceMapProjection C).app P.right).f 0 ≫
          ((normalizedCofaceMapComplex C).map f.right).f 0) := Category.assoc _ _ _
    _ = P.hom.app (SimplexCategory.mk 0) ≫
        (f.right.app (SimplexCategory.mk 0) ≫
          ((normalizedCofaceMapProjection C).app Q.right).f 0) := congrArg (fun k => _ ≫ k) h0
    _ = (P.hom.app (SimplexCategory.mk 0) ≫ f.right.app (SimplexCategory.mk 0)) ≫
        ((normalizedCofaceMapProjection C).app Q.right).f 0 := (Category.assoc _ _ _).symm
    _ = (f.left ≫ Q.hom.app (SimplexCategory.mk 0)) ≫
        ((normalizedCofaceMapProjection C).app Q.right).f 0 :=
      congrArg (fun k => k ≫ _) hw.symm
    _ = _ := Category.assoc _ _ _

/-- The native derived comparison uses the degree-zero point square of the actual map. -/
@[reassoc]
theorem naturality_zero {P Q : CosimplicialObject.Augmented C} (f : P ⟶ Q) :
    (coaugmentation P).f 0 ≫ ((normalizedCofaceMapComplex C).map f.right).f 0 =
      f.left ≫ (coaugmentation Q).f 0 := by
  have h := congrArg
    (fun g : (CochainComplex.single₀ C).obj P.left ⟶ complex Q => g.f 0) (naturality f)
  simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using! h

end AlgebraicTopology.NormalizedCoaugmentation

namespace CategoryTheory.CosimplicialObject.Augmented

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  {P Q : CosimplicialObject.Augmented C} (f : P ⟶ Q)
  (hP : ∀ n : ℕ, Injective (P.right.obj (SimplexCategory.mk n)))
  (hQ : ∀ n : ℕ, Injective (Q.right.obj (SimplexCategory.mk n)))
  (edP : NormalizedCoaugmentation.MappedExtraCodegeneracy F P)
  (edQ : NormalizedCoaugmentation.MappedExtraCodegeneracy F Q)

/-- A normalized map intertwines the actual coaugmentations of the two earned resolutions. -/
@[reassoc]
theorem normalizedInjectiveResolution_ι_comp_map :
    (normalizedInjectiveResolution F P hP edP).ι ≫
        (normalizedCofaceMapComplex C).map f.right =
      (CochainComplex.single₀ C).map f.left ≫
        (normalizedInjectiveResolution F Q hQ edQ).ι :=
  NormalizedCoaugmentation.naturality f

/-- The literal normalized cochain map is homotopic to the native injective descent. The
source and target resolutions are explicit, and their comparison squares are earned. -/
def normalizedInjectiveResolutionDescHomotopy :
    _root_.Homotopy ((normalizedCofaceMapComplex C).map f.right)
      (InjectiveResolution.desc f.left
        (normalizedInjectiveResolution F Q hQ edQ)
        (normalizedInjectiveResolution F P hP edP)) :=
  InjectiveResolution.descHomotopy f.left
    (I := normalizedInjectiveResolution F P hP edP)
    (J := normalizedInjectiveResolution F Q hQ edQ)
    ((normalizedCofaceMapComplex C).map f.right)
    (InjectiveResolution.desc f.left
      (normalizedInjectiveResolution F Q hQ edQ)
      (normalizedInjectiveResolution F P hP edP))
    (normalizedInjectiveResolution_ι_comp_map F f hP hQ edP edQ)
    (InjectiveResolution.desc_commutes f.left _ _)

/-- The actual normalized map and native descent give the same cohomology map. -/
theorem normalizedInjectiveResolution_homologyMap_eq_desc (n : ℕ) :
    HomologicalComplex.homologyMap ((normalizedCofaceMapComplex C).map f.right) n =
      HomologicalComplex.homologyMap
        (InjectiveResolution.desc f.left
          (normalizedInjectiveResolution F Q hQ edQ)
          (normalizedInjectiveResolution F P hP edP)) n :=
  (normalizedInjectiveResolutionDescHomotopy F f hP hQ edP edQ).homologyMap_eq n

end CategoryTheory.CosimplicialObject.Augmented

end
