/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Native complex and homotopy maps as functors of additive coefficients

The native category of additive functors supplies the coefficient
objects and morphisms. Existing native complex and homotopy maps give
functors out of that category, with native identity and composition laws.
The existing quotient factors are natural in the additive coefficient
functor itself. All original complex shapes and category universes are
retained.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v u' v' w

namespace CategoryTheory.AdditiveFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {ι : Type w} (c : ComplexShape ι)

/-- Existing native complex maps are functorial in the native additive coefficient category. -/
def homologicalComplexFunctor : (C ⥤+ D) ⥤
    (HomologicalComplex C c ⥤ HomologicalComplex D c) where
  obj F := F.obj.mapHomologicalComplex c
  map τ := ((AdditiveFunctor.forget C D).map τ).mapHomologicalComplex c
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id]
    exact NatTrans.mapHomologicalComplex_id c F.obj
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp]
    exact NatTrans.mapHomologicalComplex_comp c _ _

/-- Existing native homotopy maps are functorial in the same additive coefficient category. -/
def homotopyCategoryFunctor : (C ⥤+ D) ⥤
    (HomotopyCategory C c ⥤ HomotopyCategory D c) where
  obj F := F.obj.mapHomotopyCategory c
  map τ := ((AdditiveFunctor.forget C D).map τ).mapHomotopyCategory c
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id]
    exact NatTrans.mapHomotopyCategory_id c F.obj
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp]
    exact NatTrans.mapHomotopyCategory_comp c _ _

@[simp] theorem homologicalComplexFunctor_obj (F : C ⥤+ D) :
    (homologicalComplexFunctor c).obj F = F.obj.mapHomologicalComplex c := rfl

@[simp] theorem homotopyCategoryFunctor_obj (F : C ⥤+ D) :
    (homotopyCategoryFunctor c).obj F = F.obj.mapHomotopyCategory c := rfl

/-- Each coefficient morphism is the actual native original complex coefficient map. -/
theorem homologicalComplexFunctor_map_app {F G : C ⥤+ D} (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    ((homologicalComplexFunctor c).map τ).app K =
      (((AdditiveFunctor.forget C D).map τ).mapHomologicalComplex c).app K := rfl

/-- On every original complex, the homotopy coefficient map retains the native complex map. -/
theorem homotopyCategoryFunctor_map_original {F G : C ⥤+ D} (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    ((homotopyCategoryFunctor c).map τ).app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient D c).map
        ((((AdditiveFunctor.forget C D).map τ).mapHomologicalComplex c).app K) := rfl

/-- The native quotient factors are natural across all additive coefficient functors. -/
def quotientFactors :
    homotopyCategoryFunctor c ⋙
        ((Functor.whiskeringLeft (HomologicalComplex C c) (HomotopyCategory C c)
          (HomotopyCategory D c)).obj (HomotopyCategory.quotient C c)) ≅
      homologicalComplexFunctor c ⋙
        ((Functor.whiskeringRight (HomologicalComplex C c) (HomologicalComplex D c)
          (HomotopyCategory D c)).obj (HomotopyCategory.quotient D c)) :=
  NatIso.ofComponents (fun F => F.obj.mapHomotopyCategoryFactors c) (by
    intro F G τ
    ext K
    let σ := (AdditiveFunctor.forget C D).map τ
    change (σ.mapHomotopyCategory c).app ((HomotopyCategory.quotient C c).obj K) ≫
        (G.obj.mapHomotopyCategoryFactors c).hom.app K =
      (F.obj.mapHomotopyCategoryFactors c).hom.app K ≫
        (HomotopyCategory.quotient D c).map ((σ.mapHomologicalComplex c).app K)
    have h : (σ.mapHomotopyCategory c).app ((HomotopyCategory.quotient C c).obj K) =
        (HomotopyCategory.quotient D c).map ((σ.mapHomologicalComplex c).app K) := rfl
    rw [Functor.mapHomotopyCategoryFactors_hom_app,
      Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id, Category.id_comp, h])

end CategoryTheory.AdditiveFunctor
