/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.Induction
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Unbundled Lie actions as enveloping-algebra module actions

The universal property extends a Lie-module representation L -> End_R(M) to U_R(L).
Pulling back the native endomorphism-module action gives a U_R(L)-module on the original
coefficient carrier. Its Lie-generator and ground-scalar actions agree with the given actions.
Equivariant R-linear maps are exactly U_R(L)-linear maps for these extended actions. This
provides the coefficient interface needed to use the native category ModuleCat U_R(L), with
independent scalar, Lie and coefficient universes.
-/

@[expose] public section
noncomputable section

universe u v w w'

namespace LieModule

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
  (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Extend the given Lie action through the universal enveloping algebra. -/
def universalEnvelopingAction : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R M :=
  UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)

/-- A Lie generator acts by the original coefficient bracket. -/
theorem universalEnvelopingAction_ι (x : L) (m : M) :
    universalEnvelopingAction R L M (UniversalEnvelopingAlgebra.ι R x) m = ⁅x, m⁆ := by
  rw [universalEnvelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The extended representation retains the original ground-scalar action. -/
theorem universalEnvelopingAction_algebraMap (r : R) (m : M) :
    universalEnvelopingAction R L M (algebraMap R (UniversalEnvelopingAlgebra R L) r) m =
      r • m := by
  rw [(universalEnvelopingAction R L M).commutes]
  rfl

/-- Pull the native endomorphism-module action back through the extended representation. -/
@[instance_reducible]
def universalEnvelopingModule : Module (UniversalEnvelopingAlgebra R L) M :=
  Module.compHom M (universalEnvelopingAction R L M).toRingHom

/-- The resulting module action is evaluation of the extended representation. -/
theorem universalEnvelopingModule_smul (a : UniversalEnvelopingAlgebra R L) (m : M) :
    letI := universalEnvelopingModule R L M
    a • m = universalEnvelopingAction R L M a m := rfl

/-- Restricting the generator action recovers the given Lie-module action. -/
theorem universalEnvelopingModule_smul_ι (x : L) (m : M) :
    letI := universalEnvelopingModule R L M
    (UniversalEnvelopingAlgebra.ι R x) • m = ⁅x, m⁆ := by
  change universalEnvelopingAction R L M (UniversalEnvelopingAlgebra.ι R x) m = ⁅x, m⁆
  exact universalEnvelopingAction_ι R L M x m

/-- Restricting ground scalars recovers the given R-module action. -/
theorem universalEnvelopingModule_smul_algebraMap (r : R) (m : M) :
    letI := universalEnvelopingModule R L M
    (algebraMap R (UniversalEnvelopingAlgebra R L) r) • m = r • m := by
  change universalEnvelopingAction R L M
    (algebraMap R (UniversalEnvelopingAlgebra R L) r) m = r • m
  exact universalEnvelopingAction_algebraMap R L M r m

/-- The extended action is compatible with the original scalar tower. -/
def universalEnvelopingScalarTower :
    letI := universalEnvelopingModule R L M
    IsScalarTower R (UniversalEnvelopingAlgebra R L) M := by
  letI := universalEnvelopingModule R L M
  exact
    { smul_assoc := by
        intro r a m
        change universalEnvelopingAction R L M (r • a) m =
          r • universalEnvelopingAction R L M a m
        rw [map_smul, LinearMap.smul_apply] }

end LieModule

namespace LieModuleHom

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- An equivariant coefficient map commutes with every enveloping-algebra operator. -/
theorem universalEnvelopingAction_map (f : M →ₗ⁅R,L⁆ N)
    (a : UniversalEnvelopingAlgebra R L) (m : M) :
    f (LieModule.universalEnvelopingAction R L M a m) =
      LieModule.universalEnvelopingAction R L N a (f m) := by
  have h : ∀ a : UniversalEnvelopingAlgebra R L, ∀ m : M,
      f (LieModule.universalEnvelopingAction R L M a m) =
        LieModule.universalEnvelopingAction R L N a (f m) := by
    intro a
    refine UniversalEnvelopingAlgebra.induction R L
      (C := fun b => ∀ m : M,
        f (LieModule.universalEnvelopingAction R L M b m) =
          LieModule.universalEnvelopingAction R L N b (f m)) ?_ ?_ ?_ ?_ a
    · intro r m
      rw [LieModule.universalEnvelopingAction_algebraMap,
        LieModule.universalEnvelopingAction_algebraMap]
      exact f.map_smul r m
    · intro x m
      rw [LieModule.universalEnvelopingAction_ι, LieModule.universalEnvelopingAction_ι]
      exact f.map_lie x m
    · intro a b ha hb m
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
    · intro a b ha hb m
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
      have hadd :
          f (LieModule.universalEnvelopingAction R L M a m +
            LieModule.universalEnvelopingAction R L M b m) =
          f (LieModule.universalEnvelopingAction R L M a m) +
            f (LieModule.universalEnvelopingAction R L M b m) := by
        simpa only [LieModuleHom.coe_toLinearMap] using
          f.toLinearMap.map_add (LieModule.universalEnvelopingAction R L M a m)
            (LieModule.universalEnvelopingAction R L M b m)
      exact hadd.trans (congrArg₂ (· + ·) (ha m) (hb m))
  exact h a m

/-- Regard an equivariant R-linear map as linear over the extended enveloping action. -/
def toUniversalEnvelopingLinearMap (f : M →ₗ⁅R,L⁆ N) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    M →ₗ[UniversalEnvelopingAlgebra R L] N := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a m
        change f (LieModule.universalEnvelopingAction R L M a m) =
          LieModule.universalEnvelopingAction R L N a (f m)
        exact universalEnvelopingAction_map f a m }

/-- Recover a Lie-module map by restricting enveloping-linear maps to scalars and generators. -/
def ofUniversalEnvelopingLinearMap :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    (M →ₗ[UniversalEnvelopingAlgebra R L] N) → (M →ₗ⁅R,L⁆ N) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  intro f
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro r m
        have h := f.map_smul (algebraMap R (UniversalEnvelopingAlgebra R L) r) m
        change f (LieModule.universalEnvelopingAction R L M
          (algebraMap R (UniversalEnvelopingAlgebra R L) r) m) =
          LieModule.universalEnvelopingAction R L N
            (algebraMap R (UniversalEnvelopingAlgebra R L) r) (f m) at h
        simpa only [LieModule.universalEnvelopingAction_algebraMap, RingHom.id_apply] using h
      map_lie' := by
        intro x m
        have h := f.map_smul (UniversalEnvelopingAlgebra.ι R x) m
        change f (LieModule.universalEnvelopingAction R L M
          (UniversalEnvelopingAlgebra.ι R x) m) =
          LieModule.universalEnvelopingAction R L N
            (UniversalEnvelopingAlgebra.ι R x) (f m) at h
        simpa only [LieModule.universalEnvelopingAction_ι] using h }

/-- Equivariant R-linear maps and extended enveloping-linear maps have the same hom-set. -/
def universalEnvelopingHomEquiv :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    (M →ₗ⁅R,L⁆ N) ≃ (M →ₗ[UniversalEnvelopingAlgebra R L] N) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  exact
    { toFun := toUniversalEnvelopingLinearMap
      invFun := ofUniversalEnvelopingLinearMap
      left_inv := by intro f; apply LieModuleHom.ext; intro m; rfl
      right_inv := by intro f; apply LinearMap.ext; intro m; rfl }

end LieModuleHom
