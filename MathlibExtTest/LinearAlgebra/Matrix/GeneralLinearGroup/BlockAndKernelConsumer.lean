/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Whitehead
import MathlibExt.Topology.Algebra.Group.Matrix.GeneralLinearGroup
import MathlibExt.Topology.Algebra.Group.Matrix.KernelPaddedCommutator
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete block, coefficient and kernel consumers

Ordered block unipotents, six-factor diagonal units, subgroup coefficient maps
and stabilization are evaluated on nonzero matrices. The real-product kernel
contains two noncommuting units; their padded commutator has a nonidentity
entry in the connected component supplied by the public theorem.
-/

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped commutatorElement

namespace BlockAndKernelConsumer

open Matrix.GeneralLinearGroup
open Matrix.GeneralLinearGroup.BlockElementary

private def blockA : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 2
private def blockC : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 3

/-- Both cons formulas evaluate an ordered upper/lower block product. -/
example :
    ((blockAltProd [Sum.inl blockA, Sum.inr blockC] :
      GL (Fin 1 ⊕ Fin 1) ℚ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) =
      Matrix.fromBlocks (fun _ _ => 7) (fun _ _ => 2)
        (fun _ _ => 3) (fun _ _ => 1) := by
  simp only [blockAltProd_cons_inl, blockAltProd_cons_inr, blockAltProd_nil]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [blockA, blockC, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply]

/-- The ordered nonzero product belongs to the public elementary subgroup. -/
example :
    blockAltProd [Sum.inl blockA, Sum.inr blockC] ∈
      elementarySubgroup (Fin 1 ⊕ Fin 1) ℚ :=
  blockAltProd_mem_elementarySubgroup _

private def rectangular : Matrix (Fin 1) (Fin 2) ℤ :=
  fun _ j => if j = 0 then 2 else 3

/-- The new public inverse applies to genuinely rectangular upper blocks. -/
example :
    (((upperUnit rectangular)⁻¹ : GL (Fin 1 ⊕ Fin 2) ℤ) :
      Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℤ)
        (Sum.inl 0) (Sum.inr 1) = -3 := by
  rw [upperUnit_inv]
  norm_num [coe_upperUnit, rectangular]

/-- The lower inverse retains the transposed rectangular coordinate. -/
example :
    (((lowerUnit rectangular)⁻¹ : GL (Fin 2 ⊕ Fin 1) ℤ) :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℤ)
        (Sum.inr 0) (Sum.inl 0) = -2 := by
  rw [lowerUnit_inv]
  norm_num [coe_lowerUnit, rectangular]

private def upper : GL (Fin 2) ℚ := elementary 0 1 (by decide) 2
private def lower : GL (Fin 2) ℚ := elementary 1 0 (by decide) 3

/-- The actual six-unipotent product has the diagonal unit's two opposite entries. -/
example :
    ((upperUnit (upper : Matrix (Fin 2) (Fin 2) ℚ) *
        lowerUnit (-((upper⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) *
        upperUnit (upper : Matrix (Fin 2) (Fin 2) ℚ) *
        upperUnit (-1 : Matrix (Fin 2) (Fin 2) ℚ) *
        lowerUnit (1 : Matrix (Fin 2) (Fin 2) ℚ) *
        upperUnit (-1 : Matrix (Fin 2) (Fin 2) ℚ) :
      GL (Fin 2 ⊕ Fin 2) ℚ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) =
      Matrix.fromBlocks !![1, 2; 0, 1] 0 0 !![1, -2; 0, 1] := by
  rw [diagUnit_eq_six_unipotent]
  simp only [coe_diagUnit, upper, elementary_inv, coe_elementary]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.single, Matrix.one_apply]

/-- The bundled block homomorphism preserves both off-diagonal coordinates. -/
example :
    let d := blockDiagonalHom (Fin 2) (Fin 2) ℚ (upper, lower)
    (d : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (Sum.inl 0) (Sum.inl 1) = 2 ∧
      (d : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (Sum.inr 1) (Sum.inr 0) = 3 ∧
      (d : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (Sum.inl 0) (Sum.inr 0) = 0 := by
  simp [coe_blockDiagonalHom, upper, lower, coe_elementary, Matrix.single]

/-- Right block inclusion adds an identity block before the chosen nontrivial unit. -/
example :
    let d := blockDiagonalRight (Fin 2) (Fin 2) ℚ lower
    (d : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (Sum.inl 0) (Sum.inl 0) = 1 ∧
      (d : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (Sum.inr 1) (Sum.inr 0) = 3 := by
  simp [coe_blockDiagonalRight, lower, coe_elementary, Matrix.single]

/-- An integer transvection is mapped through the genuine coefficient homomorphism. -/
example :
    ((mapRingHom (Int.castRingHom ℚ)
      (elementary (0 : Fin 2) 1 (by decide) (3 : ℤ))) :
      Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 3 := by
  simp [mapRingHom_elementary, coe_elementary, Matrix.single]

/-- The elementary subgroup map reduces the odd coefficient modulo two. -/
example :
    ((Matrix.GeneralLinearGroup.ElementarySubgroup.mapRingHom (Int.castRingHom (ZMod 2))
      (Matrix.GeneralLinearGroup.ElementarySubgroup.elementary (0 : Fin 2) 1 (by decide) (3 : ℤ)) :
      GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 1 := by
  rw [Matrix.GeneralLinearGroup.ElementarySubgroup.mapRingHom_elementary]
  norm_num [Matrix.GeneralLinearGroup.ElementarySubgroup.coe_elementary,
    coe_elementary, Matrix.single]
  change (3 : ZMod 2) = 1
  decide

/-- Subgroup stabilization retains the coefficient and adds the last identity entry. -/
example :
    let s := Matrix.GeneralLinearGroup.ElementarySubgroup.stabilization ℤ 2
      (Matrix.GeneralLinearGroup.ElementarySubgroup.elementary
        (0 : Fin 2) 1 (by decide) (3 : ℤ))
    ((s : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 3 ∧
      ((s : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 1 := by
  simp [Matrix.GeneralLinearGroup.ElementarySubgroup.coe_stabilization,
    Matrix.GeneralLinearGroup.ElementarySubgroup.coe_elementary, stabilization_elementary,
    coe_elementary, Matrix.single]
  norm_num [finSumFinEquiv]

/-- The empty-index boundary is checked at the actual new matrix coordinate. -/
example :
    ((stabilization ℤ (n := 0) (1 : GL (Fin 0) ℤ)) :
      Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 1 := by
  rw [coe_stabilization]
  rfl

private def realUpper : GL (Fin 2) ℝ := elementary 0 1 (by decide) 2
private def realLower : GL (Fin 2) ℝ := elementary 1 0 (by decide) 3

/-- The topological product equivalence computes with the algebraic public constructor. -/
example :
    prodContinuousMulEquiv (ι := Fin 2) (R := ℝ) (S := ℝ)
      ((prodSemiringEquiv (R := ℝ) (S := ℝ) (Fin 2)).symm (realUpper, realLower)) =
      (realUpper, realLower) := by
  apply Prod.ext
  · rw [prodContinuousMulEquiv_apply_fst, ← prodSemiringEquiv_apply_fst]
    exact congrArg Prod.fst
      ((prodSemiringEquiv (R := ℝ) (S := ℝ) (Fin 2)).apply_symm_apply
        (realUpper, realLower))
  · rw [prodContinuousMulEquiv_apply_snd, ← prodSemiringEquiv_apply_snd]
    exact congrArg Prod.snd
      ((prodSemiringEquiv (R := ℝ) (S := ℝ) (Fin 2)).apply_symm_apply
        (realUpper, realLower))

/-- The continuous coefficient map uses the actual first projection on real products. -/
example : Continuous (mapRingHom (n := Fin 2) (RingHom.fst ℝ ℝ)) :=
  Continuous.generalLinearGroup_mapRingHom continuous_fst

private def kernelUpper : (mapRingHom (n := Fin 2) (RingHom.fst ℝ ℝ)).ker :=
  ⟨(prodSemiringEquiv (R := ℝ) (S := ℝ) (Fin 2)).symm (1, realUpper), by
    change mapRingHom (RingHom.fst ℝ ℝ) _ = 1
    rw [← prodSemiringEquiv_apply_fst]
    simp⟩

private def kernelLower : (mapRingHom (n := Fin 2) (RingHom.fst ℝ ℝ)).ker :=
  ⟨(prodSemiringEquiv (R := ℝ) (S := ℝ) (Fin 2)).symm (1, realLower), by
    change mapRingHom (RingHom.fst ℝ ℝ) _ = 1
    rw [← prodSemiringEquiv_apply_fst]
    simp⟩

private lemma real_commutator_matrix :
    ((⁅realUpper, realLower⁆ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![43, -12; 18, -5] := by
  rw [commutatorElement_def]
  simp only [realUpper, realLower, elementary_inv, coe_mul, coe_elementary]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.one_apply]

private lemma kernel_commutator :
    (⁅kernelUpper.1, kernelLower.1⁆ : GL (Fin 2) (ℝ × ℝ)) =
      (prodSemiringEquiv (R := ℝ) (S := ℝ) (Fin 2)).symm
        (1, ⁅realUpper, realLower⁆) := by
  apply (prodSemiringEquiv (R := ℝ) (S := ℝ) (Fin 2)).injective
  simp [commutatorElement_def, kernelUpper, kernelLower]

/-- The concrete kernel commutator is nontrivial in its second coefficient. -/
example :
    ((⁅kernelUpper.1, kernelLower.1⁆ : GL (Fin 2) (ℝ × ℝ)) :
      Matrix (Fin 2) (Fin 2) (ℝ × ℝ)) 1 0 = (0, 18) := by
  rw [kernel_commutator, coe_prodSemiringEquiv_symm_apply, real_commutator_matrix]
  norm_num

/-- A nonidentity padded kernel element is in the connected component provided by the theorem. -/
example :
    ∃ z : (mapRingHom (n := Fin 2 ⊕ Fin 2) (RingHom.fst ℝ ℝ)).ker,
      (z.1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ℝ × ℝ))
          (Sum.inl 0) (Sum.inl 0) = (1, 43) ∧
        (z.1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ℝ × ℝ))
          (Sum.inl 1) (Sum.inl 0) = (0, 18) ∧
        z ∈ connectedComponent
          (1 : (mapRingHom (n := Fin 2 ⊕ Fin 2) (RingHom.fst ℝ ℝ)).ker) := by
  obtain ⟨z, hz, hc⟩ :=
    KernelPaddedCommutator.paddedCommutator_mem_connectedComponent_ker
      (RingHom.fst ℝ ℝ) kernelUpper kernelLower
  refine ⟨z, ?_, ?_, hc⟩
  all_goals
    rw [hz, coe_blockDiagonalOne]
    simp only [Matrix.fromBlocks_apply₁₁]
    rw [kernel_commutator, coe_prodSemiringEquiv_symm_apply, real_commutator_matrix]
    norm_num

end BlockAndKernelConsumer
