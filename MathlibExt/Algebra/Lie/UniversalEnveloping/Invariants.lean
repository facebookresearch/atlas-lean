/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.Submodule
public import MathlibExt.Algebra.Lie.UniversalEnveloping.Augmentation
public import Mathlib.Algebra.Lie.Abelian

/-!
# Lie invariants as augmentation-action invariants

A vector killed by every Lie generator transforms under every enveloping operator by the
scalar augmentation. The universal induction proves this statement for every operator,
including products and sums; the converse follows from the actual Lie-generator action.
The native maximal trivial Lie submodule therefore agrees with the augmentation-action
condition. No new invariant carrier encoding or coefficient-universe restriction is used.
-/

@[expose] public section
noncomputable section

universe u v w w'

namespace LieModule

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Lie-invariant vectors transform by the augmentation under every actual enveloping operator. -/
theorem action_eq_augmentation_of_invariant {m : M}
    (hm : m ∈ LieModule.maxTrivSubmodule R L M) (a : UniversalEnvelopingAlgebra R L) :
    universalEnvelopingAction R L M a m = (UniversalEnvelopingAlgebra.augmentation R L a) • m := by
  have hm' : ∀ x : L, ⁅x, m⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L M m).mp hm
  refine UniversalEnvelopingAlgebra.induction R L
    (C := fun b => universalEnvelopingAction R L M b m =
      (UniversalEnvelopingAlgebra.augmentation R L b) • m) ?_ ?_ ?_ ?_ a
  · intro r
    rw [universalEnvelopingAction_algebraMap,
      (UniversalEnvelopingAlgebra.augmentation R L).commutes]
    rfl
  · intro x
    rw [universalEnvelopingAction_ι, hm', UniversalEnvelopingAlgebra.augmentation_ι, zero_smul]
  · intro a b ha hb
    rw [map_mul, Module.End.mul_apply]
    calc
      universalEnvelopingAction R L M a (universalEnvelopingAction R L M b m) =
          universalEnvelopingAction R L M a
            ((UniversalEnvelopingAlgebra.augmentation R L b) • m) :=
        congrArg (universalEnvelopingAction R L M a) hb
      _ = (UniversalEnvelopingAlgebra.augmentation R L b) •
          universalEnvelopingAction R L M a m :=
        (universalEnvelopingAction R L M a).map_smul _ _
      _ = (UniversalEnvelopingAlgebra.augmentation R L b) •
          ((UniversalEnvelopingAlgebra.augmentation R L a) • m) :=
        congrArg (fun x : M => (UniversalEnvelopingAlgebra.augmentation R L b) • x) ha
      _ = (UniversalEnvelopingAlgebra.augmentation R L a *
          UniversalEnvelopingAlgebra.augmentation R L b) • m := by rw [smul_smul, mul_comm]
      _ = (UniversalEnvelopingAlgebra.augmentation R L (a * b)) • m :=
        congrArg (fun r : R => r • m)
          ((UniversalEnvelopingAlgebra.augmentation R L).map_mul a b).symm
  · intro a b ha hb
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]

/-- The native Lie-invariant submodule is exactly the augmentation-action condition. -/
theorem mem_maxTriv_iff_action_eq_augmentation (m : M) :
    m ∈ LieModule.maxTrivSubmodule R L M ↔
      ∀ a : UniversalEnvelopingAlgebra R L,
        universalEnvelopingAction R L M a m =
          (UniversalEnvelopingAlgebra.augmentation R L a) • m := by
  constructor
  · intro hm a
    exact action_eq_augmentation_of_invariant R L hm a
  · intro hm
    apply (LieModule.mem_maxTrivSubmodule R L M m).mpr
    intro x
    simpa only [universalEnvelopingAction_ι, UniversalEnvelopingAlgebra.augmentation_ι,
      zero_smul] using hm (UniversalEnvelopingAlgebra.ι R x)

/-- Coefficient Lie maps preserve the actual augmentation-action invariant condition. -/
theorem action_eq_augmentation_map
    {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) {m : M}
    (hm : ∀ a : UniversalEnvelopingAlgebra R L,
      universalEnvelopingAction R L M a m =
        (UniversalEnvelopingAlgebra.augmentation R L a) • m) :
    ∀ a : UniversalEnvelopingAlgebra R L,
      universalEnvelopingAction R L N a (f m) =
        (UniversalEnvelopingAlgebra.augmentation R L a) • f m := by
  have hInv : m ∈ LieModule.maxTrivSubmodule R L M :=
    (mem_maxTriv_iff_action_eq_augmentation R L m).mpr hm
  have hMap : f m ∈ LieModule.maxTrivSubmodule R L N := by
    apply (LieModule.mem_maxTrivSubmodule R L N (f m)).mpr
    intro x
    have hx : ⁅x, m⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L M m).mp hInv x
    exact (f.map_lie x m).symm.trans (congrArg f hx |>.trans (f.map_zero))
  intro a
  exact action_eq_augmentation_of_invariant R L hMap a

end LieModule
