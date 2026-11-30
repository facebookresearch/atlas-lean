/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorQuotientCompatibility
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Tactic.Ring

/-!
# Nonzero tensor quotient classes detected modulo three

The coefficient factors are ZMod 6 and its lift into a higher universe, with ordinary integer
Lie action. Reduction modulo three followed by multiplication is equivariant into ZMod 3 with
doubled integer action. Its actual descent detects the nonzero pure class of two units and
kills 3 tensor 1. The Lie generator has detected value 2, and the native enveloping quotient
comparison retains these represented coefficients without a flatness premise.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieTensorQuotient

private abbrev M := ZMod 6
private abbrev N := ULift.{1} M
private abbrev P := ZMod 3
private abbrev U := UniversalEnvelopingAlgebra ℤ ℤ
private instance : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
private instance : LieModule ℤ ℤ M := LieModule.ofAssociativeModule
private instance : LieRingModule ℤ N := LieRingModule.ofAssociativeModule
private instance : LieModule ℤ ℤ N := LieModule.ofAssociativeModule

private def twice : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private instance : LieRingModule ℤ P :=
  letI : LieRingModule ℤ P := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom P twice

private instance : LieModule ℤ ℤ P := by
  letI : LieRingModule ℤ P := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ P := LieModule.ofAssociativeModule
  exact LieModule.compLieHom P twice

private abbrev cast3 := ZMod.castHom (by decide : 3 ∣ 6) P

private def castM : M →ₗ[ℤ] P where
  toFun := cast3
  map_add' := cast3.map_add
  map_smul' z m := by
    change cast3 (z • m) = z • cast3 m
    exact map_zsmul cast3.toAddMonoidHom z m

private def castN : N →ₗ[ℤ] P :=
  castM.comp (ULift.moduleEquiv : N ≃ₗ[ℤ] M).toLinearMap

private def S : LieSubmodule ℤ ℤ M :=
  { castM.ker with
    lie_mem := by
      intro x m hm
      change castM (x • m) = 0
      have h : castM m = 0 := hm
      rw [castM.map_smul, h, smul_zero] }

private def T : LieSubmodule ℤ ℤ N :=
  { castN.ker with
    lie_mem := by
      intro x n hn
      change castN (x • n) = 0
      have h : castN n = 0 := hn
      rw [castN.map_smul, h, smul_zero] }

private def mulCast (m : M) : N →ₗ[ℤ] P where
  toFun n := castM m * castN n
  map_add' n₁ n₂ := by rw [castN.map_add, mul_add]
  map_smul' z n := by
    rw [castN.map_smul]
    simp only [zsmul_eq_mul, RingHom.id_apply]
    ring

private def pairing : M →ₗ⁅ℤ,ℤ⁆ N →ₗ[ℤ] P where
  toLinearMap :=
    { toFun := mulCast
      map_add' := by
        intro m₁ m₂
        apply LinearMap.ext
        intro n
        change castM (m₁ + m₂) * castN n = castM m₁ * castN n + castM m₂ * castN n
        rw [castM.map_add, add_mul]
      map_smul' := by
        intro z m
        apply LinearMap.ext
        intro n
        change castM (z • m) * castN n = z • (castM m * castN n)
        rw [castM.map_smul]
        simp only [zsmul_eq_mul, RingHom.id_apply]
        ring }
  map_lie' := by
    intro x m
    apply LinearMap.ext
    intro n
    change castM (x • m) * castN n =
      ((2 : ℤ) • x) • (castM m * castN n) - castM m * castN (x • n)
    rw [castM.map_smul, castN.map_smul]
    simp only [zsmul_eq_mul, Int.cast_mul]
    ring

private theorem hS : ∀ m ∈ S, ∀ n, pairing m n = 0 := by
  intro m hm n
  change castM m * castN n = 0
  have h : castM m = 0 := hm
  rw [h, zero_mul]

private theorem hT : ∀ m, ∀ n ∈ T, pairing m n = 0 := by
  intro m n hn
  change castM m * castN n = 0
  have h : castN n = 0 := hn
  rw [h, mul_zero]

private abbrev Q := (M ⧸ S) ⊗[ℤ] (N ⧸ T)
private abbrev W := TensorProduct.LieModule.quotientRelations S T
private def desc : Q →ₗ⁅ℤ,ℤ⁆ P := TensorProduct.LieModule.bilinearQuotientDesc S T pairing hS hT

private theorem desc_tmul (m : M) (n : N) :
    desc (LieSubmodule.Quotient.mk' S m ⊗ₜ[ℤ] LieSubmodule.Quotient.mk' T n) =
      castM m * castN n :=
  TensorProduct.LieModule.bilinearQuotientDesc_tmul_mk S T pairing hS hT m n

private theorem value_one :
    desc (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
      LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) = (1 : P) := by
  rw [desc_tmul]
  change cast3 (1 : M) * cast3 (1 : M) = 1
  rw [map_one, one_mul]

private theorem three_mem : (3 : M) ∈ S := by
  change cast3 (3 : M) = 0
  have h : cast3 (3 : M) = (3 : P) := map_natCast cast3 3
  exact h.trans (by decide : (3 : P) = 0)

private def rawPairing :
    {f : M →ₗ⁅ℤ,ℤ⁆ N →ₗ[ℤ] P //
      (∀ m ∈ S, ∀ n, f m n = 0) ∧ (∀ m, ∀ n ∈ T, f m n = 0)} :=
  ⟨pairing, hS, hT⟩

example :
    desc (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
      LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) = (1 : P) := value_one

example : (TensorProduct.LieModule.bilinearQuotientHomEquiv S T).symm rawPairing = desc := rfl

example : (TensorProduct.LieModule.bilinearQuotientHomEquiv S T desc).val = pairing :=
  congrArg Subtype.val ((TensorProduct.LieModule.bilinearQuotientHomEquiv S T).apply_symm_apply
    rawPairing)

example : (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) : Q) ≠ 0 := by
  intro h
  have hd := congrArg desc h
  rw [value_one, map_zero] at hd
  exact (by decide : (1 : P) ≠ 0) hd

example : (LieSubmodule.Quotient.mk' S (3 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) : Q) = 0 := by
  rw [(LieSubmodule.Quotient.mk_eq_zero S).mpr three_mem, TensorProduct.zero_tmul]

example : TensorProduct.LieModule.quotientProjection S T
    ((1 : M) ⊗ₜ[ℤ] (ULift.up (1 : M) : N)) ≠ 0 := by
  intro h
  have hd := congrArg desc h
  change desc (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) = desc 0 at hd
  rw [value_one, map_zero] at hd
  exact (by decide : (1 : P) ≠ 0) hd

example : TensorProduct.LieModule.quotientTensorEquiv S T
    (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
      LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) =
        LieSubmodule.Quotient.mk' W ((1 : M) ⊗ₜ[ℤ] (ULift.up (1 : M) : N)) :=
  TensorProduct.LieModule.quotientTensorEquiv_tmul_mk S T (1 : M) (ULift.up (1 : M))

example : LieSubmodule.Quotient.mk' W ((3 : M) ⊗ₜ[ℤ] (ULift.up (1 : M) : N)) = 0 := by
  have h := TensorProduct.LieModule.quotientTensorEquiv_tmul_mk S T
    (3 : M) (ULift.up (1 : M))
  rw [(LieSubmodule.Quotient.mk_eq_zero S).mpr three_mem,
    TensorProduct.zero_tmul, map_zero] at h
  exact h.symm

example : LieSubmodule.Quotient.mk' W
    ((1 : M) ⊗ₜ[ℤ] (ULift.up (1 : M) : N)) ≠ 0 := by
  intro h
  have hd := congrArg (fun q : (M ⊗[ℤ] N) ⧸ W =>
    desc ((TensorProduct.LieModule.quotientTensorEquiv S T).symm q)) h
  rw [TensorProduct.LieModule.quotientTensorEquiv_symm_mk_tmul,
    value_one, map_zero, map_zero] at hd
  exact (by decide : (1 : P) ≠ 0) hd

example : desc ⁅(1 : ℤ), (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) : Q)⁆ = (2 : P) := by
  rw [desc.map_lie, value_one]
  change (2 : ℤ) • (1 : P) = 2
  decide

example : desc (LieModule.universalEnvelopingAction ℤ ℤ Q
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
        LieSubmodule.Quotient.mk' T (ULift.up (1 : M)))) = (2 : P) := by
  rw [LieModule.universalEnvelopingAction_ι, desc.map_lie, value_one]
  change (2 : ℤ) • (1 : P) = 2
  decide

example :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
      (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    letI := LieModule.universalEnvelopingModule ℤ ℤ ((M ⊗[ℤ] N) ⧸ W)
    TensorProduct.LieModule.envelopingQuotientTensorEquiv S T
      (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
        LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) =
          LieSubmodule.Quotient.mk' W ((1 : M) ⊗ₜ[ℤ] (ULift.up (1 : M) : N)) :=
  TensorProduct.LieModule.envelopingQuotientTensorEquiv_tmul_mk S T
    (1 : M) (ULift.up (1 : M))

example : desc (Bialgebra.tensorRepresentation
    (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
    (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
        LieSubmodule.Quotient.mk' T (ULift.up (1 : M)))) = (2 : P) := by
  have h := TensorProduct.LieModule.bilinearQuotientDesc_coproduct_action S T pairing hS hT
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
        LieSubmodule.Quotient.mk' T (ULift.up (1 : M)))
  change desc (Bialgebra.tensorRepresentation
    (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
    (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
      (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
        LieSubmodule.Quotient.mk' T (ULift.up (1 : M)))) =
      LieModule.universalEnvelopingAction ℤ ℤ P (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ))
        (desc (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
          LieSubmodule.Quotient.mk' T (ULift.up (1 : M)))) at h
  rw [value_one, LieModule.universalEnvelopingAction_ι] at h
  have hv : ⁅(1 : ℤ), (1 : P)⁆ = (2 : P) := by
    change (2 : ℤ) • (1 : P) = 2
    decide
  exact h.trans hv

end MathlibExtTest.LieTensorQuotient
