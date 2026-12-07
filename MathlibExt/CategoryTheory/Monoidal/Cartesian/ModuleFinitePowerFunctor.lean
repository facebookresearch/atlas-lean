/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower

/-!
# The chosen finite power as a functor of the internal module

Each arrow acts coordinatewise on the original iterated Cartesian product. The empty power
uses the same specified terminal-carrier module for every input module.
-/

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (Z : ModuleObjCat R) (hZ : IsTerminal Z.X) (n : ℕ)

private theorem map_projection_aux {M N : ModuleObjCat R} (f : M ⟶ N) (i : Fin n) :
    moduleLift N Z hZ n (fun j ↦ projection M Z n j ≫ f) ≫ projection N Z n i =
      projection M Z n i ≫ f := by
  apply hom_ext
  rw [comp_hom, moduleLift_hom, carrierLift_projection]

/-- The endofunctor of chosen finite powers, acting by the original module lift. -/
@[expose] def powerFunctor : ModuleObjCat R ⥤ ModuleObjCat R where
  obj M := power M Z n
  map {M N} f := moduleLift N Z hZ n (fun i ↦ projection M Z n i ≫ f)
  map_id M := by
    apply (moduleIsLimit M Z hZ n).hom_ext
    rintro ⟨i⟩
    change moduleLift M Z hZ n (fun j ↦ projection M Z n j ≫ 𝟙 M) ≫ projection M Z n i =
      𝟙 (power M Z n) ≫ projection M Z n i
    rw [map_projection_aux, Category.comp_id, Category.id_comp]
  map_comp {M N P} f g := by
    apply (moduleIsLimit P Z hZ n).hom_ext
    rintro ⟨i⟩
    let mf := moduleLift N Z hZ n (fun j ↦ projection M Z n j ≫ f)
    let mg := moduleLift P Z hZ n (fun j ↦ projection N Z n j ≫ g)
    change moduleLift P Z hZ n (fun j ↦ projection M Z n j ≫ (f ≫ g)) ≫
      projection P Z n i = (mf ≫ mg) ≫ projection P Z n i
    calc
      _ = projection M Z n i ≫ (f ≫ g) := map_projection_aux Z hZ n (f ≫ g) i
      _ = (mf ≫ projection N Z n i) ≫ g := by
        rw [show mf ≫ projection N Z n i = projection M Z n i ≫ f from
          map_projection_aux Z hZ n f i, Category.assoc]
      _ = mf ≫ (mg ≫ projection P Z n i) := by
        rw [Category.assoc, show mg ≫ projection P Z n i = projection N Z n i ≫ g from
          map_projection_aux Z hZ n g i]
      _ = _ := (Category.assoc _ _ _).symm

/-- The map of the power functor is the original module lift of the postcomposed projections. -/
theorem powerFunctor_map {M N : ModuleObjCat R} (f : M ⟶ N) :
    (powerFunctor Z hZ n).map f = moduleLift N Z hZ n (fun i ↦ projection M Z n i ≫ f) := rfl

/-- Projecting after a power map is postcomposition by the original module arrow. -/
@[reassoc (attr := simp)] theorem powerFunctor_map_projection {M N : ModuleObjCat R}
    (f : M ⟶ N) (i : Fin n) :
    (powerFunctor Z hZ n).map f ≫ projection N Z n i = projection M Z n i ≫ f :=
  map_projection_aux Z hZ n f i

/-- Each original coordinate projection is a natural transformation to the identity functor. -/
def powerProjection (i : Fin n) : powerFunctor Z hZ n ⟶ 𝟭 (ModuleObjCat R) where
  app M := projection M Z n i
  naturality {_ _} f := powerFunctor_map_projection Z hZ n f i

/-- The component of a natural projection is the original module projection. -/
@[simp] theorem powerProjection_app (i : Fin n) (M : ModuleObjCat R) :
    (powerProjection Z hZ n i).app M = projection M Z n i := by rfl

end CategoryTheory.ModuleObjCat.FinitePower
