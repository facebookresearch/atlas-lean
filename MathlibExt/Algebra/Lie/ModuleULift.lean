/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Module.ULift

/-!
# Universe lifts of unbundled Lie modules

The action on a lifted coefficient is [x,up(m)]=up([x,m]). It gives a Lie-ring module without
any scalar or unit assumption, and a compatible R-Lie module when the original action is one.
Equivariant up/down maps are inverse, coefficient homomorphisms lift pointwise, and two
successive lifts flatten by up(up(m))↦up(m). The scalar, Lie and coefficient worlds are
independent. This construction uses unbundled LieModuleHom and LieModuleEquiv; no coefficient
category or imported-source wrapper is needed.
-/

@[expose] public section
noncomputable section

universe u v w w' w'' z z'

namespace ULift

variable (L : Type v) [LieRing L] (M : Type w) [AddCommGroup M] [LieRingModule L M]

/-- Lift a Lie-ring action pointwise on the coefficient carrier. -/
instance lieRingModule : LieRingModule L (ULift.{z,w} M) where
  bracket x m := ULift.up ⁅x, m.down⁆
  add_lie x y m := by apply ULift.ext; exact add_lie x y m.down
  lie_add x m n := by apply ULift.ext; exact lie_add x m.down n.down
  leibniz_lie x y m := by apply ULift.ext; exact leibniz_lie x y m.down

@[simp]
theorem lie_up (x : L) (m : M) : ⁅x, (ULift.up m : ULift.{z,w} M)⁆ = ULift.up ⁅x, m⁆ := rfl

variable (R : Type u) [CommRing R] [LieAlgebra R L] [Module R M] [LieModule R L M]

/-- The lifted Lie action is compatible with the existing lifted scalar module. -/
instance lieModule : LieModule R L (ULift.{z,w} M) where
  smul_lie r x m := by apply ULift.ext; exact smul_lie r x m.down
  lie_smul r x m := by apply ULift.ext; exact lie_smul r x m.down

/-- The coefficient lift, as an equivariant linear map. -/
def upLieModuleHom : M →ₗ⁅R,L⁆ ULift.{z,w} M where
  toLinearMap := (ULift.moduleEquiv : ULift.{z,w} M ≃ₗ[R] M).symm.toLinearMap
  map_lie' := by intro x m; rfl

/-- Remove a coefficient lift, equivariantly. -/
def downLieModuleHom : ULift.{z,w} M →ₗ⁅R,L⁆ M where
  toLinearMap := (ULift.moduleEquiv : ULift.{z,w} M ≃ₗ[R] M).toLinearMap
  map_lie' := by intro x m; rfl

@[simp]
theorem upLieModuleHom_apply (m : M) : upLieModuleHom L M R m = ULift.up m := rfl
@[simp]
theorem downLieModuleHom_apply (m : ULift.{z,w} M) : downLieModuleHom L M R m = m.down := rfl

/-- Equivariant removal of a coefficient lift, with inverse given by up. -/
def lieModuleEquiv : ULift.{z,w} M ≃ₗ⁅R,L⁆ M :=
  { downLieModuleHom L M R with
    invFun := ULift.up
    left_inv := by intro m; cases m; rfl
    right_inv := fun _ => rfl }

/-- Flatten two coefficient lifts, retaining their common maximum height. -/
def flattenLieModuleEquiv : ULift.{z',max z w} (ULift.{z,w} M) ≃ₗ⁅R,L⁆ ULift.{max z z',w} M where
  toFun m := ULift.up m.down.down
  invFun m := ULift.up (ULift.up m.down)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by intro x m; rfl
  left_inv m := by rcases m with ⟨⟨m⟩⟩; rfl
  right_inv m := by rcases m with ⟨m⟩; rfl

@[simp]
theorem flattenLieModuleEquiv_up_up (m : M) :
    flattenLieModuleEquiv L M R (ULift.up (ULift.up m)) = ULift.up m := rfl

end ULift

namespace LieModuleHom

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} {N : Type w'} {P : Type w''}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Lift an equivariant coefficient map between independently sized coefficient carriers. -/
def ulift (f : M →ₗ⁅R,L⁆ N) : ULift.{z,w} M →ₗ⁅R,L⁆ ULift.{z,w'} N where
  toLinearMap := (ULift.moduleEquiv : ULift.{z,w'} N ≃ₗ[R] N).symm.toLinearMap.comp
    (f.toLinearMap.comp (ULift.moduleEquiv : ULift.{z,w} M ≃ₗ[R] M).toLinearMap)
  map_lie' := by
    intro x m
    apply ULift.ext
    exact f.map_lie x m.down

@[simp]
theorem ulift_up (f : M →ₗ⁅R,L⁆ N) (m : M) : ulift f (ULift.up m) = ULift.up (f m) := rfl

@[simp]
theorem ulift_id : ulift (LieModuleHom.id : M →ₗ⁅R,L⁆ M) = LieModuleHom.id := by
  ext m
  apply ULift.ext
  rfl

@[simp]
theorem ulift_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) :
    ulift (g.comp f) = (ulift g).comp (ulift f) := by
  ext m
  apply ULift.ext
  rfl

/-- Lifting a map commutes with the equivariant coefficient inclusion. -/
theorem ulift_comp_up (f : M →ₗ⁅R,L⁆ N) :
    (ulift f).comp (ULift.upLieModuleHom L M R) = (ULift.upLieModuleHom L N R).comp f := by
  ext m
  apply ULift.ext
  rfl

/-- Removing a lift commutes with the original coefficient map. -/
theorem down_comp_ulift (f : M →ₗ⁅R,L⁆ N) :
    (ULift.downLieModuleHom L N R).comp (ulift f) = f.comp (ULift.downLieModuleHom L M R) := by
  ext m
  rfl

end LieModuleHom
