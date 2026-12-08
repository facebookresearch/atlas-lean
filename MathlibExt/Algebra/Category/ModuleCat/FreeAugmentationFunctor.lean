/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ConstantUnitFunctor
public import MathlibExt.Algebra.Category.ModuleCat.FreeBraided
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# The actual free-module augmentation as a monoidal natural transformation

The native free-module functor has a natural augmentation to the
actual constant tensor-unit functor. Every original basis vector
maps to the scalar unit. Native free-module tensor and unit
comparisons prove monoidality of this natural transformation.

This yields actual native local bimonoid and Hopf augmentation
components without assuming any output preservation law.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u

namespace ModuleCat.FreeAugmentation

variable (R : Type u) [CommRing R]
local notation "F" => ModuleCat.free R
local notation "G" => Functor.constantUnit (Type u) (ModuleCat.{u} R)

local instance : F.LaxBraided := ModuleCat.FreeBraided.laxBraided R

/-- The actual original free-module basis augmentation, natural in the original type. -/
def augmentation : F ⟶ G where
  app X := ModuleCat.freeDesc (fun _ : X => (1 : R))
  naturality {X Y} f := by
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc (fun _ : Y => (1 : R)) (F.map f (ModuleCat.freeMk x)) =
      ModuleCat.freeDesc (fun _ : X => (1 : R)) (ModuleCat.freeMk x)
    rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]

/-- Every actual free-module basis vector has the original scalar-unit augmentation. -/
@[simp] theorem augmentation_freeMk (X : Type u) (x : X) :
    (augmentation R).app X (ModuleCat.freeMk x) = 1 :=
  ModuleCat.freeDesc_apply (fun _ : X => (1 : R)) x

/-- The actual augmentation uses the native unit comparison at the original tensor unit. -/
theorem augmentation_unit :
    (augmentation R).app (𝟙_ (Type u)) = η F := by
  apply ModuleCat.free_hom_ext
  intro x
  simp only [augmentation_freeMk, ModuleCat.free_η_freeMk]

/-- Native free-module tensor and unit formulas prove actual monoidality. -/
instance augmentation_isMonoidal : NatTrans.IsMonoidal (augmentation R) where
  unit := by
    change ε F ≫ (augmentation R).app (𝟙_ (Type u)) = 𝟙 _
    rw [augmentation_unit, Functor.Monoidal.ε_η]
  tensor X Y := by
    apply (cancel_epi (δ F X Y)).mp
    rw [← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp]
    apply ModuleCat.free_hom_ext
    intro z
    change (augmentation R).app (X ⊗ Y) (ModuleCat.freeMk z) =
      (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        (((augmentation R).app X ⊗ₘ (augmentation R).app Y)
          (δ F X Y (ModuleCat.freeMk z)))
    rw [augmentation_freeMk, ModuleCat.free_δ_freeMk, ModuleCat.tensorHom_tmul,
      augmentation_freeMk, augmentation_freeMk]
    change (1 : R) = 1 * 1
    simp only [mul_one]

/-- Original type maps commute with the actual original free-module augmentation. -/
@[reassoc]
theorem augmentation_naturality {X Y : Type u} (f : X ⟶ Y) :
    F.map f ≫ (augmentation R).app Y = (augmentation R).app X :=
  (augmentation R).naturality f

end ModuleCat.FreeAugmentation
