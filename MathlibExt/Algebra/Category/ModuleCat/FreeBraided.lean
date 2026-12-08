/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Braided free modules in the canonical coefficient universe

The native free-module tensor comparison sends a tensor of generators
to the corresponding pair. It therefore preserves the native braiding.
Composing it with the existing lifted-scalar restriction gives a strong
monoidal free-module functor in the coefficient category with lifted
unit. Its projective objects come from the native free modules and the
existing scalar equivalence.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u v

namespace ModuleCat.FreeBraided

variable (R : Type u) [CommRing R]

/-- The native free-module functor is braided by its already constructed basis tensor maps. -/
def laxBraided : (ModuleCat.free R).LaxBraided where
  toLaxMonoidal := inferInstance
  braided X Y := by
    apply (cancel_epi (Functor.Monoidal.μIso (ModuleCat.free R) X Y).inv).mp
    apply ModuleCat.free_hom_ext
    intro z
    change (ModuleCat.free R).map (β_ X Y).hom
        (μ (ModuleCat.free R) X Y (δ (ModuleCat.free R) X Y (ModuleCat.freeMk z))) =
      μ (ModuleCat.free R) Y X
        ((β_ ((ModuleCat.free R).obj X) ((ModuleCat.free R).obj Y)).hom
          (δ (ModuleCat.free R) X Y (ModuleCat.freeMk z)))
    rw [ModuleCat.free_δ_freeMk, ModuleCat.free_μ_freeMk_tmul_freeMk,
      ModuleCat.free_map_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.free_μ_freeMk_tmul_freeMk]
    rfl

end ModuleCat.FreeBraided

namespace ModuleCat.UniverseScalarRestriction

variable (R : Type u) [CommRing R]

local instance restrictionMonoidal : (toOriginal.{u, v} R).Monoidal := monoidal R

/-- The canonical scalar restriction is braided by its existing tensor interchange equation. -/
def restrictionLaxBraided : (toOriginal.{u, v} R).LaxBraided where
  toLaxMonoidal := (monoidal R).toLaxMonoidal
  braided M N := tensorIso_braiding R M N

/-- Free modules received in the canonical lifted-unit coefficient category. -/
def freeModules : Type (max u v) ⥤ Modules.{u, v} R :=
  ModuleCat.free (LiftedRing.{u, v} R) ⋙ toOriginal.{u, v} R

/-- This functor uses the native free comparison and the existing scalar-restriction comparison. -/
instance freeModules_monoidal : (freeModules.{u, v} R).Monoidal := by
  unfold freeModules
  infer_instance

/-- Its actual comparisons respect the native symmetric interchange. -/
instance freeModules_laxBraided : (freeModules.{u, v} R).LaxBraided := by
  letI : (ModuleCat.free (LiftedRing.{u, v} R)).LaxBraided :=
    FreeBraided.laxBraided (LiftedRing.{u, v} R)
  letI : (toOriginal.{u, v} R).LaxBraided := restrictionLaxBraided R
  unfold freeModules
  infer_instance

/-- Maps on canonical free generators retain the native free-map formula. -/
@[simp] theorem freeModules_map_freeMk {X Y : Type (max u v)} (f : X ⟶ Y) (x : X) :
    (freeModules.{u, v} R).map f (ModuleCat.freeMk x) = ModuleCat.freeMk (f x) :=
  ModuleCat.free_map_apply f x

/-- The actual coefficient-universe comparison retains the native free tensor generator formula. -/
@[simp] theorem freeModules_μ_freeMk_tmul_freeMk {X Y : Type (max u v)} (x : X) (y : Y) :
    μ (freeModules.{u, v} R) X Y (ModuleCat.freeMk x ⊗ₜ[R] ModuleCat.freeMk y) =
      ModuleCat.freeMk (x, y) := by
  change μ (ModuleCat.free (LiftedRing.{u, v} R)) X Y
    (ModuleCat.freeMk x ⊗ₜ[LiftedRing.{u, v} R] ModuleCat.freeMk y) = _
  exact ModuleCat.free_μ_freeMk_tmul_freeMk x y

/-- The free objects are projective in the actual coefficient category, by scalar equivalence. -/
theorem freeModules_projective (X : Type (max u v)) :
    Projective ((freeModules.{u, v} R).obj X) := by
  let e := moduleEquivalence.{u, v} R
  letI : Projective ((ModuleCat.free (LiftedRing.{u, v} R)).obj X) := by
    change Projective (ModuleCat.of (LiftedRing.{u, v} R) (X →₀ LiftedRing.{u, v} R))
    infer_instance
  exact (e.map_projective_iff _).2 inferInstance

end ModuleCat.UniverseScalarRestriction
