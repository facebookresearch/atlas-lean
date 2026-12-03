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

A coherently idempotent pointed endofunctor has a genuine idempotent monad structure.
A left-exact modality additionally requires preservation of finite limits. The functor,
unit and inverse image-unit multiplication are retained in both presentations.

The factorization and induction proofs reuse the generic pointed-endofunctor API. They
require no cohesive structure, scalar object, or choice of a concrete geometric model.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory


universe v u

/-- A left-exact reflective modality, presented as a coherently idempotent pointed endofunctor.
This presentation is convenient for concrete presheaf and sheaf models where the endofunctor and
its unit are easier to construct than the reflective subcategory. -/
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

/-- An idempotent monad whose functor preserves finite limits determines a left-exact modality.
The monad laws identify its two unit maps on a reflected object, while invertibility of the
multiplication makes that common unit invertible. -/
noncomputable def ofIdempotentMonad
    (T : Monad C) [IsIso T.μ] [PreservesFiniteLimits T.toFunctor] :
    LeftExactModality C where
  functor := T.toFunctor
  unit := T.η
  map_unit X := T.map_unit_app X
  unit_functor_isIso X :=
    isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)
  preservesFiniteLimits := inferInstance

/-- An object is modal when the unit into its reflection is invertible. -/
abbrev IsModal (X : C) : Prop := IsIso (M.unit.app X)

/-- The canonical isomorphism from a modal object to its reflection. -/
def unitIso (X : C) [hX : IsIso (M.unit.app X)] : X ≅ M.functor.obj X :=
  @asIso C _ X (M.functor.obj X) (M.unit.app X) hX

/-- Extend a map into a modal object uniquely across the modality unit. -/
def factor {X Y : C} [hY : IsIso (M.unit.app Y)] (f : X ⟶ Y) : M.functor.obj X ⟶ Y :=
  M.functor.map f ≫
    @inv C _ Y (M.functor.obj Y) (M.unit.app Y) hY

/-- Modal extension agrees with the original map after precomposition by the unit. -/
@[reassoc (attr := simp)]
theorem unit_factor {X Y : C} [IsIso (M.unit.app Y)] (f : X ⟶ Y) :
    M.unit.app X ≫ M.factor f = f := by
  rw [factor]
  exact PointedEndofunctor.unit_factor M.functor M.unit f

/-- Modal extension is the unique factorization through the modality unit. -/
theorem factor_unique {X Y : C} [hY : IsIso (M.unit.app Y)] (f : X ⟶ Y)
    (g : M.functor.obj X ⟶ Y) (hg : M.unit.app X ≫ g = f) :
    g = M.factor f := by
  exact PointedEndofunctor.factor_unique M.functor M.unit (M.map_unit X) f g hg

/-- Modal induction: maps from `X` to a modal target are equivalently maps from `Im X` to it. -/
def homEquiv {X Y : C} [IsIso (M.unit.app Y)] :
    (M.functor.obj X ⟶ Y) ≃ (X ⟶ Y) where
  toFun g := M.unit.app X ≫ g
  invFun := M.factor
  left_inv g := (M.factor_unique _ g rfl).symm
  right_inv := M.unit_factor

@[simp]
theorem homEquiv_apply {X Y : C} [IsIso (M.unit.app Y)]
    (g : M.functor.obj X ⟶ Y) :
    M.homEquiv g = M.unit.app X ≫ g :=
  rfl

@[simp]
theorem homEquiv_symm_apply {X Y : C} [IsIso (M.unit.app Y)] (f : X ⟶ Y) :
    M.homEquiv.symm f = M.factor f :=
  rfl

/-- Modal extension commutes with postcomposition by a map between modal targets. -/
@[reassoc]
theorem factor_comp {X Y Z : C} [IsIso (M.unit.app Y)] [IsIso (M.unit.app Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    M.factor (f ≫ g) = M.factor f ≫ g :=
  PointedEndofunctor.factor_comp M.functor M.unit f g

/-- Modal extension is natural under precomposition in its source. -/
theorem factor_precomp {W X Y : C} [IsIso (M.unit.app Y)]
    (h : W ⟶ X) (f : X ⟶ Y) :
    M.factor (h ≫ f) = M.functor.map h ≫ M.factor f := by
  exact PointedEndofunctor.factor_precomp M.functor M.unit h f

/-- Factoring the modality unit itself gives the identity of the reflected object. -/
@[simp]
theorem factor_unit (X : C) :
    letI := M.unit_functor_isIso X
    M.factor (M.unit.app X) = 𝟙 (M.functor.obj X) := by
  let := M.unit_functor_isIso X
  exact (M.factor_unique (M.unit.app X) (𝟙 _) (Category.comp_id _)).symm

/-- The modality functor preserves finite limits. -/
instance : PreservesFiniteLimits M.functor :=
  M.preservesFiniteLimits

end LeftExactModality


namespace LeftExactModality

variable {C : Type u} [Category.{v} C] (M : LeftExactModality C)

/-- The actual given unit coherence and image-unit invertibility construct
the original modality's idempotent monad. -/
abbrev toMonad : Monad C :=
  Monad.ofCoherentUnit M.functor M.unit M.map_unit M.unit_functor_isIso

/-- The monad's actual functor is exactly the original modality functor. -/
@[simp]
theorem toMonad_functor : M.toMonad.toFunctor = M.functor :=
  rfl

/-- The monad's actual unit is exactly the original modality unit. -/
@[simp]
theorem toMonad_unit : M.toMonad.η = M.unit :=
  rfl

/-- The monad's actual multiplication is the inverse original image unit. -/
@[simp]
theorem toMonad_mul_app (X : C) :
    M.toMonad.μ.app X =
      @inv C _ _ _ (M.unit.app (M.functor.obj X)) (M.unit_functor_isIso X) :=
  rfl

/-- The actual monad retains the given primitive finite-limit preservation. -/
instance toMonadPreservesFiniteLimits : PreservesFiniteLimits M.toMonad.toFunctor :=
  M.preservesFiniteLimits

/-- The actual monad presentation recovers the exact original modality,
including its functor, unit and primitive finite-limit law. -/
@[simp]
theorem ofIdempotentMonad_toMonad : ofIdempotentMonad M.toMonad = M := by
  cases M
  rfl

/-- The pointed modality presentation of an actual idempotent left-exact
monad compares back to that monad, with identity functor and unit maps and
the original multiplication. -/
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
