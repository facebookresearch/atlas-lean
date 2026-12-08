/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyCocommutative

/-!
# Bidegree components of earned CE homology coproducts

The native graded tensor coproduct descent defines projection to a
chosen bidegree. Composing the actual CE homology coproduct with this
projection gives its `(p, q)` component on homology in degree `p + q`.
The native tensor-map coordinate equations prove that actual homology
maps of Lie maps commute with these component coproducts.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v

namespace ChevalleyEilenberg.HomologyProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "H" X => ((functor R).obj X).X

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- Projection from the actual graded tensor coproduct to a chosen CE homology bidegree. -/
def tensorProjection (X : Eligible R) (p q n : ℕ) :
    (H X ⊗ H X) n ⟶ H X p ⊗ H X q :=
  GradedObject.Monoidal.tensorObjDesc (fun i j _ =>
    if hi : i = p then
      if hj : j = q then eqToHom (by subst i; subst j; rfl) else 0
    else 0)

/-- The native inclusion followed by projection is the specified diagonal coordinate map. -/
@[reassoc (attr := simp)] theorem ι_tensorProjection (X : Eligible R)
    (i j p q n : ℕ) (hij : i + j = n) :
    GradedObject.Monoidal.ιTensorObj (H X) (H X) i j n hij ≫ tensorProjection R X p q n =
      if hi : i = p then
        if hj : j = q then eqToHom (by subst i; subst j; rfl) else 0
      else 0 := by
  rw [tensorProjection, GradedObject.Monoidal.ι_tensorObjDesc]

/-- The chosen native tensor inclusion is a section of its bidegree projection. -/
@[reassoc (attr := simp)] theorem ι_tensorProjection_self (X : Eligible R)
    (p q n : ℕ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (H X) (H X) p q n hpq ≫ tensorProjection R X p q n =
      𝟙 (H X p ⊗ H X q) := by
  simp only [ι_tensorProjection, dif_pos rfl, eqToHom_refl]

/-- Native tensor maps of actual Lie-induced homology maps preserve the chosen bidegree projection. -/
@[reassoc] theorem tensorProjection_naturality {X Y : Eligible R} (f : X ⟶ Y)
    (p q n : ℕ) :
    ((((functor R).map f).hom ⊗ₘ ((functor R).map f).hom) n) ≫
        tensorProjection R Y p q n =
      tensorProjection R X p q n ≫
        (((functor R).map f).hom p ⊗ₘ ((functor R).map f).hom q) := by
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j hij
  rw [GradedObject.Monoidal.ι_tensorHom_assoc, ι_tensorProjection_assoc,
    ι_tensorProjection]
  by_cases hi : i = p
  · by_cases hj : j = q
    · subst i; subst j
      simp only [dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · simp only [dif_pos hi, dif_neg hj, zero_comp, comp_zero]
  · simp only [dif_neg hi, zero_comp, comp_zero]

/-- The actual `(p, q)` CE homology coproduct component on homology in degree `p + q`. -/
def comulComponent (X : Eligible R) (p q : ℕ) : H X (p + q) ⟶ H X p ⊗ H X q :=
  ComonObj.comul (X := H X) (p + q) ≫ tensorProjection R X p q (p + q)

/-- Lie maps preserve the actual bidegree coproduct components on their native homology maps. -/
@[reassoc] theorem comulComponent_naturality {X Y : Eligible R} (f : X ⟶ Y) (p q : ℕ) :
    ((functor R).map f).hom (p + q) ≫ comulComponent R Y p q =
      comulComponent R X p q ≫
        (((functor R).map f).hom p ⊗ₘ ((functor R).map f).hom q) := by
  have h := congrArg (fun g => g (p + q)) (functor_map_comul R f)
  rw [comulComponent, comulComponent, ← Category.assoc, h, Category.assoc,
    tensorProjection_naturality, ← Category.assoc]

/-- Successive Lie maps act successively on each actual bidegree coproduct component. -/
theorem comulComponent_map_comp {X Y Z : Eligible R} (f : X ⟶ Y) (g : Y ⟶ Z) (p q : ℕ) :
    ((functor R).map f).hom (p + q) ≫ ((functor R).map g).hom (p + q) ≫
        comulComponent R Z p q =
      comulComponent R X p q ≫
        ((((functor R).map f).hom p ≫ ((functor R).map g).hom p) ⊗ₘ
          (((functor R).map f).hom q ≫ ((functor R).map g).hom q)) := by
  rw [comulComponent_naturality, ← Category.assoc,
    comulComponent_naturality_assoc, tensorHom_comp_tensorHom]

end ChevalleyEilenberg.HomologyProjectiveFlat
