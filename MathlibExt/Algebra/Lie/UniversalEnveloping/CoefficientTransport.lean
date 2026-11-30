/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.ModuleAction
public import MathlibExt.Algebra.Lie.UniversalEnveloping.Augmentation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Lie intertwiners and restricted enveloping coefficients

For f : L -> L', native restriction of scalars along U(f) is the coefficient-change functor
from ModuleCat U_R(L') to ModuleCat U_R(L). Its generators act by the original f(x).
A ground-linear map intertwining the Lie actions along f is linear over U_R(L) into those
restricted coefficients. Scalar and generator actions recover the intertwiner, giving the
hom-set correspondence without identifying source and target carrier universes.
-/

@[expose] public section
noncomputable section

universe u v v' w w'

namespace LieHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]

/-- A Lie intertwiner commutes with the enveloping operators after U(f) changes coefficients. -/
theorem universalEnvelopingAction_intertwines (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
    (a : UniversalEnvelopingAlgebra R L) (m : M) :
    g (LieModule.universalEnvelopingAction R L M a m) =
      LieModule.universalEnvelopingAction R L' N (UniversalEnvelopingAlgebra.map R f a) (g m) := by
  have h : ∀ a : UniversalEnvelopingAlgebra R L, ∀ m : M,
      g (LieModule.universalEnvelopingAction R L M a m) =
        LieModule.universalEnvelopingAction R L' N (UniversalEnvelopingAlgebra.map R f a)
          (g m) := by
    intro a
    refine UniversalEnvelopingAlgebra.induction R L
      (C := fun b => ∀ m : M,
        g (LieModule.universalEnvelopingAction R L M b m) =
          LieModule.universalEnvelopingAction R L' N (UniversalEnvelopingAlgebra.map R f b)
            (g m)) ?_ ?_ ?_ ?_ a
    · intro r m
      rw [LieModule.universalEnvelopingAction_algebraMap,
        (UniversalEnvelopingAlgebra.map R f).commutes,
        LieModule.universalEnvelopingAction_algebraMap]
      exact g.map_smul r m
    · intro x m
      rw [LieModule.universalEnvelopingAction_ι, UniversalEnvelopingAlgebra.map_ι,
        LieModule.universalEnvelopingAction_ι]
      exact hg x m
    · intro a b ha hb m
      rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
    · intro a b ha hb m
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        g.map_add, ha, hb]
  exact h a m

/-- Convert a Lie intertwiner to a map into the native restricted enveloping module. -/
def toRestrictedEnvelopingLinearMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L' N
    letI : Module (UniversalEnvelopingAlgebra R L) N :=
      Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
    M →ₗ[UniversalEnvelopingAlgebra R L] N := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L' N
  letI : Module (UniversalEnvelopingAlgebra R L) N :=
    Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro a m
        change g (LieModule.universalEnvelopingAction R L M a m) =
          LieModule.universalEnvelopingAction R L' N (UniversalEnvelopingAlgebra.map R f a)
            (g m)
        exact universalEnvelopingAction_intertwines f g hg a m }

/-- Recover ground linearity from the scalar action in the restricted enveloping module. -/
def ofRestrictedEnvelopingLinearMap (f : L →ₗ⁅R⁆ L') :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L' N
    letI : Module (UniversalEnvelopingAlgebra R L) N :=
      Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
    (M →ₗ[UniversalEnvelopingAlgebra R L] N) → (M →ₗ[R] N) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L' N
  letI : Module (UniversalEnvelopingAlgebra R L) N :=
    Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
  intro g
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro r m
        have h := g.map_smul (algebraMap R (UniversalEnvelopingAlgebra R L) r) m
        change g (LieModule.universalEnvelopingAction R L M
          (algebraMap R (UniversalEnvelopingAlgebra R L) r) m) =
          LieModule.universalEnvelopingAction R L' N
            (UniversalEnvelopingAlgebra.map R f
              (algebraMap R (UniversalEnvelopingAlgebra R L) r)) (g m) at h
        simpa only [(UniversalEnvelopingAlgebra.map R f).commutes,
          LieModule.universalEnvelopingAction_algebraMap, RingHom.id_apply] using h }

/-- Generator linearity recovers the original joint Lie action equation. -/
theorem ofRestrictedEnvelopingLinearMap_lie (f : L →ₗ⁅R⁆ L') :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L' N
    letI : Module (UniversalEnvelopingAlgebra R L) N :=
      Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
    ∀ (g : M →ₗ[UniversalEnvelopingAlgebra R L] N) (x : L) (m : M),
      ofRestrictedEnvelopingLinearMap f g ⁅x, m⁆ =
        ⁅f x, ofRestrictedEnvelopingLinearMap f g m⁆ := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L' N
  letI : Module (UniversalEnvelopingAlgebra R L) N :=
    Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
  intro g x m
  have h := g.map_smul (UniversalEnvelopingAlgebra.ι R x) m
  change g (LieModule.universalEnvelopingAction R L M (UniversalEnvelopingAlgebra.ι R x) m) =
    LieModule.universalEnvelopingAction R L' N
      (UniversalEnvelopingAlgebra.map R f (UniversalEnvelopingAlgebra.ι R x)) (g m) at h
  change g ⁅x, m⁆ = ⁅f x, g m⁆
  simpa only [UniversalEnvelopingAlgebra.map_ι, LieModule.universalEnvelopingAction_ι] using h

/-- Lie maps into pulled-back coefficients correspond to native restricted enveloping maps. -/
def restrictedEnvelopingHomEquiv (f : L →ₗ⁅R⁆ L') :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L' N
    letI : Module (UniversalEnvelopingAlgebra R L) N :=
      Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
    letI : LieRingModule L N := LieRingModule.compLieHom N f
    (M →ₗ⁅R,L⁆ N) ≃ (M →ₗ[UniversalEnvelopingAlgebra R L] N) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L' N
  letI : Module (UniversalEnvelopingAlgebra R L) N :=
    Module.compHom N (UniversalEnvelopingAlgebra.map R f).toRingHom
  letI : LieRingModule L N := LieRingModule.compLieHom N f
  exact
    { toFun := fun g => toRestrictedEnvelopingLinearMap f g.toLinearMap (by
        intro x m
        exact g.map_lie x m)
      invFun := fun g =>
        { ofRestrictedEnvelopingLinearMap f g with
          map_lie' := by
            intro x m
            exact ofRestrictedEnvelopingLinearMap_lie f g x m }
      left_inv := by intro g; apply LieModuleHom.ext; intro m; rfl
      right_inv := by intro g; apply LinearMap.ext; intro m; rfl }

end LieHom

namespace UniversalEnvelopingAlgebra

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']

/-- The native coefficient-change functor acts on Lie generators through f. -/
theorem restrictedCoefficient_generator (f : L →ₗ⁅R⁆ L')
    (N : ModuleCat.{w} (UniversalEnvelopingAlgebra R L')) (x : L) (m : N) :
    (((ModuleCat.restrictScalars (map R f).toRingHom).obj N).smul (ι R x)).asHom m =
      (N.smul (ι R (f x))).asHom m := by
  change (N.smul ((map R f).toRingHom (ι R x))).asHom m =
    (N.smul (ι R (f x))).asHom m
  exact congrArg (fun a : UniversalEnvelopingAlgebra R L' => (N.smul a).asHom m)
    (map_ι R f x)

/-- The native coefficient-change functor retains the ground scalar image. -/
theorem restrictedCoefficient_scalar (f : L →ₗ⁅R⁆ L')
    (N : ModuleCat.{w} (UniversalEnvelopingAlgebra R L')) (r : R) (m : N) :
    (((ModuleCat.restrictScalars (map R f).toRingHom).obj N).smul
        (algebraMap R (UniversalEnvelopingAlgebra R L) r)).asHom m =
      (N.smul (algebraMap R (UniversalEnvelopingAlgebra R L') r)).asHom m := by
  change (N.smul ((map R f).toRingHom
      (algebraMap R (UniversalEnvelopingAlgebra R L) r))).asHom m =
    (N.smul (algebraMap R (UniversalEnvelopingAlgebra R L') r)).asHom m
  exact congrArg (fun a : UniversalEnvelopingAlgebra R L' => (N.smul a).asHom m)
    ((map R f).commutes r)

end UniversalEnvelopingAlgebra
