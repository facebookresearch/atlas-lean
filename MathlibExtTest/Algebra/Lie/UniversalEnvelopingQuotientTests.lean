/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.Quotient
public import Mathlib.Data.ZMod.Basic

/-!
# Actual nonzero classes under enveloping quotient transport

The doubled integer action on ZMod 6 has an equivariant doubling map whose kernel contains
3 and excludes 1. The Lie quotient class of 1 is nonzero. The derived enveloping quotient
equivalence retains that class and kills the represented 3, through the actual surjective
quotient projection rather than a supplied quotient isomorphism.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.UniversalEnvelopingQuotient

private abbrev M := ZMod 6
private abbrev U := UniversalEnvelopingAlgebra ℤ ℤ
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
private theorem one_not_mem : (1 : M) ∉ S := by
  change ¬ ((1 : M) + (1 : M) = 0)
  decide
private theorem three_mem : (3 : M) ∈ S := by
  change (3 : M) + (3 : M) = 0
  decide

example : (LieSubmodule.Quotient.mk' S (1 : M) : M ⧸ S) ≠ 0 := by
  intro h
  exact one_not_mem ((LieSubmodule.Quotient.mk_eq_zero S).mp h)

example : (LieSubmodule.Quotient.mk' S (3 : M) : M ⧸ S) = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero S).mpr three_mem

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
    LieSubmodule.envelopingQuotientEquiv S (Submodule.Quotient.mk (1 : M)) =
      LieSubmodule.Quotient.mk' S (1 : M) := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
  exact LieSubmodule.envelopingQuotientEquiv_mk S (1 : M)

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
    LieSubmodule.envelopingQuotientEquiv S (Submodule.Quotient.mk (3 : M)) = 0 := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
  rw [LieSubmodule.envelopingQuotientEquiv_mk]
  exact (LieSubmodule.Quotient.mk_eq_zero S).mpr three_mem

example :
    letI := LieModule.universalEnvelopingModule ℤ ℤ M
    letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
    LieSubmodule.envelopingQuotientEquiv S (Submodule.Quotient.mk (1 : M)) ≠ 0 := by
  letI := LieModule.universalEnvelopingModule ℤ ℤ M
  letI := LieModule.universalEnvelopingModule ℤ ℤ (M ⧸ S)
  rw [LieSubmodule.envelopingQuotientEquiv_mk]
  intro h
  exact one_not_mem ((LieSubmodule.Quotient.mk_eq_zero S).mp h)

end MathlibExtTest.UniversalEnvelopingQuotient
