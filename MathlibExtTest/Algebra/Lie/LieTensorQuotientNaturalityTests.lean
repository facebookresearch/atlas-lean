/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorQuotientNaturality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Tactic.Ring

/-!
# Joint coefficient naturality on nonzero quotient tensors

Negation is an actual Lie-module isomorphism on both torsion factors, in independent
universes. Its quotient maps are involutions. Simultaneous factor changes preserve the
modulo-three product of two units, while doubling the target changes the descended value
to 2. The forward and inverse tensor quotient squares use the actual relation quotient,
and bilinear pullback and descent satisfy the same coefficient change.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieTensorQuotientNaturality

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
    exact map_zsmul cast3.toAddMonoidHom m z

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
    simp only [zsmul_eq_mul]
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
        simp only [zsmul_eq_mul]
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
  have h : cast3 (3 : M) = (3 : P) := cast3.map_natCast 3
  exact h.trans (by decide : (3 : P) = 0)

private def rawPairing :
    {f : M →ₗ⁅ℤ,ℤ⁆ N →ₗ[ℤ] P //
      (∀ m ∈ S, ∀ n, f m n = 0) ∧ (∀ m, ∀ n ∈ T, f m n = 0)} :=
  ⟨pairing, hS, hT⟩

private def negateM : M ≃ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap := -(LinearMap.id : M →ₗ[ℤ] M)
  invFun m := -m
  left_inv m := neg_neg m
  right_inv m := neg_neg m
  map_lie' := by
    intro x m
    exact (lie_neg x m).symm

private def negateN : N ≃ₗ⁅ℤ,ℤ⁆ N where
  toLinearMap := -(LinearMap.id : N →ₗ[ℤ] N)
  invFun n := -n
  left_inv n := neg_neg n
  right_inv n := neg_neg n
  map_lie' := by
    intro x n
    exact (lie_neg x n).symm

private theorem hg : S ≤ S.comap negateM.toLieModuleHom := by
  intro m hm
  change castM (-m) = 0
  have h : castM m = 0 := hm
  rw [castM.map_neg, h, neg_zero]

private theorem hh : T ≤ T.comap negateN.toLieModuleHom := by
  intro n hn
  change castN (-n) = 0
  have h : castN n = 0 := hn
  rw [castN.map_neg, h, neg_zero]

private def quotientNegM := LieSubmodule.mapQ S S negateM.toLieModuleHom hg
private def quotientNegN := LieSubmodule.mapQ T T negateN.toLieModuleHom hh
private def factors : Q →ₗ⁅ℤ,ℤ⁆ Q := TensorProduct.LieModule.map quotientNegM quotientNegN
private def relationMap : ((M ⊗[ℤ] N) ⧸ W) →ₗ⁅ℤ,ℤ⁆ (M ⊗[ℤ] N) ⧸ W :=
  LieSubmodule.mapQ W W (TensorProduct.LieModule.map negateM.toLieModuleHom negateN.toLieModuleHom)
    (TensorProduct.LieModule.quotientRelations_le_comap negateM.toLieModuleHom
      negateN.toLieModuleHom S T S T hg hh)

private def doubleP : P →ₗ⁅ℤ,ℤ⁆ P where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x p
    exact (lie_smul (2 : ℤ) x p).symm

private def changed := TensorProduct.LieModule.bilinearCoefficientMap
  negateM.toLieModuleHom negateN.toLieModuleHom doubleP pairing
private theorem changed_vanishes :
    (∀ m ∈ S, ∀ n, changed m n = 0) ∧ (∀ m, ∀ n ∈ T, changed m n = 0) :=
  TensorProduct.LieModule.bilinearCoefficientMap_vanishes negateM.toLieModuleHom
    negateN.toLieModuleHom doubleP pairing S T S T hg hh hS hT
private def descChanged : Q →ₗ⁅ℤ,ℤ⁆ P :=
  TensorProduct.LieModule.bilinearQuotientDesc S T changed changed_vanishes.1 changed_vanishes.2

private theorem descChanged_tmul (m : M) (n : N) :
    descChanged (LieSubmodule.Quotient.mk' S m ⊗ₜ[ℤ] LieSubmodule.Quotient.mk' T n) =
      doubleP (pairing (negateM m) (negateN n)) := by
  have H := TensorProduct.LieModule.bilinearQuotientDesc_tmul_mk S T changed
    changed_vanishes.1 changed_vanishes.2 m n
  exact H.trans (TensorProduct.LieModule.bilinearCoefficientMap_apply negateM.toLieModuleHom
    negateN.toLieModuleHom doubleP pairing m n)

private theorem changed_one :
    descChanged (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
      LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) = (2 : P) := by
  rw [descChanged_tmul]
  change (2 : ℤ) • (castM (-1 : M) * castN (-(ULift.up (1 : M) : N))) = 2
  rw [castM.map_neg, castN.map_neg]
  change (2 : ℤ) • (-cast3 (1 : M) * -cast3 (1 : M)) = 2
  simp only [map_one, neg_mul_neg, one_mul]
  decide

example : Function.Involutive quotientNegM := by
  intro x
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S x
  change LieSubmodule.Quotient.mk' S (-(-m)) = LieSubmodule.Quotient.mk' S m
  rw [neg_neg]

example : Function.Involutive quotientNegN := by
  intro x
  obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T x
  change LieSubmodule.Quotient.mk' T (-(-n)) = LieSubmodule.Quotient.mk' T n
  rw [neg_neg]

example : relationMap.comp (TensorProduct.LieModule.quotientTensorEquiv S T).toLieModuleHom =
    (TensorProduct.LieModule.quotientTensorEquiv S T).toLieModuleHom.comp factors :=
  TensorProduct.LieModule.quotientTensorEquiv_naturality negateM.toLieModuleHom
    negateN.toLieModuleHom S T S T hg hh

example : (TensorProduct.LieModule.quotientTensorEquiv S T).symm.toLieModuleHom.comp relationMap =
    factors.comp (TensorProduct.LieModule.quotientTensorEquiv S T).symm.toLieModuleHom :=
  TensorProduct.LieModule.quotientTensorEquiv_symm_naturality negateM.toLieModuleHom
    negateN.toLieModuleHom S T S T hg hh

example :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
      (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    letI := LieModule.universalEnvelopingModule ℤ ℤ ((M ⊗[ℤ] N) ⧸ W)
    (LieModuleHom.toUniversalEnvelopingLinearMap relationMap).comp
        (TensorProduct.LieModule.envelopingQuotientTensorEquiv S T).toLinearMap =
      (TensorProduct.LieModule.envelopingQuotientTensorEquiv S T).toLinearMap.comp
        (TensorProduct.LieModule.envelopingQuotientTensorMap negateM.toLieModuleHom
          negateN.toLieModuleHom S T S T hg hh) :=
  TensorProduct.LieModule.envelopingQuotientTensorEquiv_naturality negateM.toLieModuleHom
    negateN.toLieModuleHom S T S T hg hh

example :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
      (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    letI := LieModule.universalEnvelopingModule ℤ ℤ ((M ⊗[ℤ] N) ⧸ W)
    (TensorProduct.LieModule.envelopingQuotientTensorEquiv S T).symm.toLinearMap.comp
        (LieModuleHom.toUniversalEnvelopingLinearMap relationMap) =
      (TensorProduct.LieModule.envelopingQuotientTensorMap negateM.toLieModuleHom
        negateN.toLieModuleHom S T S T hg hh).comp
          (TensorProduct.LieModule.envelopingQuotientTensorEquiv S T).symm.toLinearMap :=
  TensorProduct.LieModule.envelopingQuotientTensorEquiv_symm_naturality negateM.toLieModuleHom
    negateN.toLieModuleHom S T S T hg hh

example : desc (factors (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)))) = (1 : P) := by
  change desc (LieSubmodule.Quotient.mk' S (-1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (-(ULift.up (1 : M) : N))) = 1
  rw [desc_tmul, castM.map_neg, castN.map_neg]
  change -cast3 (1 : M) * -cast3 (1 : M) = 1
  simp only [map_one, neg_mul_neg, one_mul]

example : descChanged = (doubleP.comp desc).comp factors :=
  TensorProduct.LieModule.bilinearQuotientDesc_coefficient_naturality negateM.toLieModuleHom
    negateN.toLieModuleHom doubleP pairing S T S T hg hh hS hT

example : descChanged (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) = (2 : P) := changed_one

example : descChanged (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M))) ≠ 0 := by
  rw [changed_one]
  exact (by decide : (2 : P) ≠ 0)

example : descChanged ⁅(1 : ℤ), (LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) : Q)⁆ = (1 : P) := by
  rw [descChanged.map_lie, changed_one]
  change (2 : ℤ) • (2 : P) = 1
  decide

example : TensorProduct.LieModule.bilinearQuotientPullback S T ((doubleP.comp desc).comp factors) =
    TensorProduct.LieModule.bilinearCoefficientMap negateM.toLieModuleHom negateN.toLieModuleHom
      doubleP (TensorProduct.LieModule.bilinearQuotientPullback S T desc) :=
  TensorProduct.LieModule.bilinearQuotientPullback_coefficient_naturality negateM.toLieModuleHom
    negateN.toLieModuleHom doubleP S T S T desc hg hh

end MathlibExtTest.LieTensorQuotientNaturality

