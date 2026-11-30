/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.Invariants
public import Mathlib.Data.ZMod.Basic

/-!
# Nonzero invariant and quotient coefficients

The integer Lie action on ZMod 6 is doubled. The kernel of the actual doubling coefficient
map contains 3 and excludes 1; its Lie and enveloping kernels have the same carrier. The
quotient class of 1 is therefore nonzero. The actual nonzero vector 3 is Lie-invariant and
transforms by augmentation under all enveloping operators, including the unit.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.UniversalEnvelopingSubmoduleInvariants

private def doubleLie : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap :=
    { toFun := fun x => x + x
      map_add' := fun x y => add_add_add_comm x y x y
      map_smul' := by
        intro r x
        simpa only [RingHom.id_apply] using (smul_add r x x).symm }
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self] <;> rfl

private abbrev M := ZMod 6
private abbrev U := UniversalEnvelopingAlgebra ℤ ℤ
private instance : LieRingModule ℤ M :=
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom M doubleLie
private instance : LieModule ℤ ℤ M := by
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ M := LieModule.ofAssociativeModule
  exact LieModule.compLieHom M doubleLie

private def double : M →ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap :=
    { toFun := fun m => m + m
      map_add' := fun m n => add_add_add_comm m n m n
      map_smul' := by
        intro r m
        simpa only [RingHom.id_apply] using (smul_add r m m).symm }
  map_lie' := by
    intro x m
    change ⁅x, m⁆ + ⁅x, m⁆ = ⁅x, m + m⁆
    exact (lie_add x m m).symm

private abbrev S := double.ker
private theorem three_mem : (3 : M) ∈ S := by
  change (3 : M) + (3 : M) = 0
  decide
private theorem one_not_mem : (1 : M) ∉ S := by
  change ¬ ((1 : M) + (1 : M) = 0)
  decide

private theorem three_invariant : (3 : M) ∈ LieModule.maxTrivSubmodule ℤ ℤ M := by
  apply (LieModule.mem_maxTrivSubmodule ℤ ℤ M (3 : M)).mpr
  intro x
  change (x + x) • (3 : M) = 0
  rw [add_smul, ← smul_add, show (3 : M) + (3 : M) = 0 by decide, smul_zero]

example : (3 : M) ∈ S := three_mem
example : (1 : M) ∉ S := one_not_mem

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    (3 : M) ∈ LieSubmodule.toEnvelopingSubmodule S := three_mem

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    (1 : M) ∉ LieSubmodule.toEnvelopingSubmodule S := one_not_mem

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    (3 : M) ∈ (LieModuleHom.toUniversalEnvelopingLinearMap double).ker := by
  rw [← LieSubmodule.toEnvelopingSubmodule_ker]
  exact three_mem

example : (Submodule.Quotient.mk (1 : M) : M ⧸ S.toSubmodule) ≠ 0 := by
  intro h
  exact one_not_mem ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mp h)

example : (3 : M) ∈ LieModule.maxTrivSubmodule ℤ ℤ M := three_invariant

example : (3 : M) ≠ 0 := by decide

example : ∀ a : U, LieModule.universalEnvelopingAction ℤ ℤ M a (3 : M) =
    (UniversalEnvelopingAlgebra.augmentation ℤ ℤ a) • (3 : M) := by
  intro a
  exact LieModule.action_eq_augmentation_of_invariant ℤ ℤ three_invariant a

example : LieModule.universalEnvelopingAction ℤ ℤ M (1 : U) (3 : M) = (3 : M) := by
  rw [map_one]
  rfl

example : (1 : M) ∉ LieModule.maxTrivSubmodule ℤ ℤ M := by
  intro h
  have hx := (LieModule.mem_maxTrivSubmodule ℤ ℤ M (1 : M)).mp h (1 : ℤ)
  change ((1 : ℤ) + (1 : ℤ)) • (1 : M) = 0 at hx
  exact (by decide : ((1 : ℤ) + (1 : ℤ)) • (1 : M) ≠ 0) hx

end MathlibExtTest.UniversalEnvelopingSubmoduleInvariants
