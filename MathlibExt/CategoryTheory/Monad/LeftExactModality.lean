/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from
`SyntheticGeometry/Cohesive/Infinitesimal.lean` and
`SyntheticGeometry/Cohesive/Modal/LeftExactMonad.lean`.
The source notices read "Copyright (c) 2026. All rights reserved." and
"Copyright (c) 2026 Tsutomu Okano. All rights reserved.", respectively.
Author: Tsutomu Okano. Licensed under the Apache License, Version 2.0.
-/
module

public import MathlibExt.CategoryTheory.PointedEndofunctor
public import MathlibExt.CategoryTheory.Monad.CoherentUnit
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Left-exact reflective modalities

A left-exact modality consists of an endofunctor `F`, a natural unit `η`,
coherence `F.map (η.app X) = η.app (F.obj X)`, invertible image units, and
preservation of finite limits. The multiplication `inv (η.app (F.obj X))`
gives its idempotent monad presentation.

The inverse construction takes an idempotent monad whose functor preserves
finite limits. The two presentations agree on the functor, unit and multiplication.
Extension to a target with invertible unit uses `PointedEndofunctor.factor`;
precomposition with the unit gives `PointedEndofunctor.homEquiv`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory


universe v u

/-- An endofunctor `F` with a natural unit `η`, coherence `F.map (η.app X) = η.app (F.obj X)`,
invertible image units `η.app (F.obj X)`, and preservation of finite limits. -/
structure LeftExactModality (C : Type u) [Category.{v} C] where
  /-- The modal reflector, regarded as an endofunctor. -/
  functor : C ⥤ C
  /-- The unit into the modal reflection. -/
  unit : 𝟭 C ⟶ functor
  /-- The two canonical units on an already reflected object agree. -/
  map_unit (X : C) : functor.map (unit.app X) = unit.app (functor.obj X)
  /-- The unit on an object in the image is invertible. -/
  unit_functor_isIso (X : C) : IsIso (unit.app (functor.obj X))
  /-- The reflector preserves all finite-limit constructions that exist. -/
  preservesFiniteLimits : PreservesFiniteLimits functor

namespace LeftExactModality

variable {C : Type u} [Category.{v} C] (M : LeftExactModality C)

/-- An idempotent monad preserving finite limits gives a left-exact modality
with functor `T.toFunctor` and unit `T.η`. -/
noncomputable def ofIdempotentMonad
    (T : Monad C) [IsIso T.μ] [PreservesFiniteLimits T.toFunctor] :
    LeftExactModality C where
  functor := T.toFunctor
  unit := T.η
  map_unit X := T.map_unit_app X
  unit_functor_isIso X :=
    isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)
  preservesFiniteLimits := inferInstance

/-- An object `X` is modal exactly when `M.unit.app X` is invertible. -/
abbrev IsModal (X : C) : Prop := IsIso (M.unit.app X)

/-- For a target `Y` with invertible unit,
`M.factor f = M.functor.map f ≫ inv (M.unit.app Y)`. -/
def factor {X Y : C} [hY : IsIso (M.unit.app Y)] (f : X ⟶ Y) : M.functor.obj X ⟶ Y :=
  PointedEndofunctor.factor M.functor M.unit f

/-- The extension satisfies `M.unit.app X ≫ M.factor f = f`. -/
@[reassoc (attr := simp)]
theorem unit_factor {X Y : C} [IsIso (M.unit.app Y)] (f : X ⟶ Y) :
    M.unit.app X ≫ M.factor f = f :=
  PointedEndofunctor.unit_factor M.functor M.unit f

/-- If `M.unit.app X ≫ g = f`, then `g = M.factor f` for a target with invertible unit. -/
theorem factor_unique {X Y : C} [hY : IsIso (M.unit.app Y)] (f : X ⟶ Y)
    (g : M.functor.obj X ⟶ Y) (hg : M.unit.app X ≫ g = f) :
    g = M.factor f := by
  exact PointedEndofunctor.factor_unique M.functor M.unit (M.map_unit X) f g hg

/-- Precomposition by `M.unit.app X` gives
`(M.functor.obj X ⟶ Y) ≃ (X ⟶ Y)` for a target `Y` with invertible unit.
The inverse is `M.factor`. -/
def homEquiv {X Y : C} [IsIso (M.unit.app Y)] :
    (M.functor.obj X ⟶ Y) ≃ (X ⟶ Y) :=
  PointedEndofunctor.homEquiv M.functor M.unit (M.map_unit X)

@[simp]
theorem homEquiv_apply {X Y : C} [IsIso (M.unit.app Y)]
    (g : M.functor.obj X ⟶ Y) :
    M.homEquiv g = M.unit.app X ≫ g :=
  rfl

@[simp]
theorem homEquiv_symm_apply {X Y : C} [IsIso (M.unit.app Y)] (f : X ⟶ Y) :
    M.homEquiv.symm f = M.factor f :=
  rfl

/-- For targets with invertible units, `M.factor (f ≫ g) = M.factor f ≫ g`. -/
@[reassoc]
theorem factor_comp {X Y Z : C} [IsIso (M.unit.app Y)] [IsIso (M.unit.app Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    M.factor (f ≫ g) = M.factor f ≫ g :=
  PointedEndofunctor.factor_comp M.functor M.unit f g

/-- Extension satisfies `M.factor (h ≫ f) = M.functor.map h ≫ M.factor f`. -/
theorem factor_precomp {W X Y : C} [IsIso (M.unit.app Y)]
    (h : W ⟶ X) (f : X ⟶ Y) :
    M.factor (h ≫ f) = M.functor.map h ≫ M.factor f := by
  exact PointedEndofunctor.factor_precomp M.functor M.unit h f

/-- Using invertibility of the image unit, `M.factor (M.unit.app X) = 𝟙 (M.functor.obj X)`. -/
@[simp]
theorem factor_unit (X : C) :
    letI := M.unit_functor_isIso X
    M.factor (M.unit.app X) = 𝟙 (M.functor.obj X) := by
  let := M.unit_functor_isIso X
  exact (M.factor_unique (M.unit.app X) (𝟙 _) (Category.comp_id _)).symm

/-- The endofunctor `M.functor` preserves finite limits. -/
instance : PreservesFiniteLimits M.functor :=
  M.preservesFiniteLimits

end LeftExactModality


namespace LeftExactModality

variable {C : Type u} [Category.{v} C] (M : LeftExactModality C)

/-- The monad with functor `M.functor`, unit `M.unit`, and multiplication
`μ.app X = inv (M.unit.app (M.functor.obj X))`. -/
abbrev toMonad : Monad C :=
  Monad.ofCoherentUnit M.functor M.unit M.map_unit M.unit_functor_isIso

/-- The underlying functor of `M.toMonad` is `M.functor`. -/
@[simp]
theorem toMonad_functor : M.toMonad.toFunctor = M.functor :=
  rfl

/-- The unit of `M.toMonad` is `M.unit`. -/
@[simp]
theorem toMonad_unit : M.toMonad.η = M.unit :=
  rfl

/-- The multiplication of `M.toMonad` at `X` is
`inv (M.unit.app (M.functor.obj X))`. -/
@[simp]
theorem toMonad_mul_app (X : C) :
    M.toMonad.μ.app X =
      @inv C _ _ _ (M.unit.app (M.functor.obj X)) (M.unit_functor_isIso X) :=
  rfl

/-- The underlying functor of `M.toMonad` preserves finite limits. -/
instance toMonadPreservesFiniteLimits : PreservesFiniteLimits M.toMonad.toFunctor :=
  M.preservesFiniteLimits

/-- The pointed presentation is recovered by `ofIdempotentMonad M.toMonad = M`. -/
@[simp]
theorem ofIdempotentMonad_toMonad : ofIdempotentMonad M.toMonad = M := by
  cases M
  rfl

/-- The isomorphism `(ofIdempotentMonad T).toMonad ≅ T` has identity components
in both directions. Its reconstructed unit and multiplication equal those of `T`. -/
def monadPresentationIso (T : Monad C) [IsIso T.μ] [PreservesFiniteLimits T.toFunctor] :
    (ofIdempotentMonad T).toMonad ≅ T :=
  MonadIso.mk (Iso.refl T.toFunctor)
    (fun X => Category.comp_id (T.η.app X))
    (fun X => by
      let : IsIso (T.η.app (T.obj X)) := (ofIdempotentMonad T).unit_functor_isIso X
      have hm : (ofIdempotentMonad T).toMonad.μ.app X = T.μ.app X := by
        change inv (T.η.app (T.obj X)) = T.μ.app X
        exact IsIso.inv_eq_of_hom_inv_id (T.left_unit X)
      change (ofIdempotentMonad T).toMonad.μ.app X ≫ 𝟙 _ = (T.map (𝟙 _) ≫ 𝟙 _) ≫ T.μ.app X
      rw [hm, T.map_id]
      simp only [Category.id_comp]
      exact Category.comp_id (T.μ.app X))

end LeftExactModality

end CategoryTheory
