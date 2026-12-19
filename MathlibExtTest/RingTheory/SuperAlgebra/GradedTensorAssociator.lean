/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociator
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorAssociator

open GradedTensorProduct

private abbrev E (n : ℕ) := ExteriorAlgebra ℚ (Fin (n + 1) → ℚ)
private abbrev G (n : ℕ) := CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin (n + 1) → ℚ))
private abbrev eb (n : ℕ) := (Pi.basisFun ℚ (Fin (n + 1))).ExteriorAlgebra
private abbrev x (n : ℕ) : E n := eb n {0}

private theorem odd_mem (n : ℕ) : x n ∈ G n 1 := by
  let b := Pi.basisFun ℚ (Fin (n + 1))
  have hcard : ({0} : Finset (Fin (n + 1))).card = 1 := Finset.card_singleton 0
  have h0 : ({0} : Finset (Fin (n + 1))).orderEmbOfFin hcard 0 = 0 :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {0} hcard 0)
  have hx : x n = CliffordAlgebra.ι (0 : QuadraticForm ℚ (Fin (n + 1) → ℚ)) (b 0) := by
    change b.ExteriorAlgebra {0} = _
    rw [ExteriorAlgebra.basis_apply_ofCard b hcard]
    simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_apply, h0, ExteriorAlgebra.ι]
  rw [hx]
  exact CliffordAlgebra.ι_mem_evenOdd_one _ _

private abbrev odd (n : ℕ) : G n 1 := ⟨x n, odd_mem n⟩
private abbrev A := G 0
private abbrev B := G 1
private abbrev C := GradedAlgebra.trivialGrading ℚ (ℚ × ℚ)
private abbrev even : ℚ × ℚ := (2, 0)

example : ¬IsUnit even := by
  simp [even, Prod.isUnit_iff]
private abbrev AB := grading A B
private abbrev BC := grading B C

private theorem hA : GradedAlgebra.IsSupercommutative A :=
  ExteriorAlgebra.evenOdd_isSupercommutative
private theorem hB : GradedAlgebra.IsSupercommutative B :=
  ExteriorAlgebra.evenOdd_isSupercommutative
private theorem hC : GradedAlgebra.IsSupercommutative C := by
  intro i j a b ha hb
  exact GradedAlgebra.trivialGrading_sign ha hb

private abbrev assoc := parityAssoc A B C hA hB hC
private abbrev leftPure : AB ᵍ⊗[ℚ] C := (x 0 ᵍ⊗ₜ[ℚ] x 1) ᵍ⊗ₜ[ℚ] even
private abbrev rightPure : A ᵍ⊗[ℚ] BC := x 0 ᵍ⊗ₜ[ℚ] (x 1 ᵍ⊗ₜ[ℚ] even)

private def leftCross : AB ᵍ⊗[ℚ] C :=
  (((1 : E 0) ᵍ⊗ₜ[ℚ] x 1) * (x 0 ᵍ⊗ₜ[ℚ] (1 : E 1)) : A ᵍ⊗[ℚ] B) ᵍ⊗ₜ[ℚ] even

private def rightCross : A ᵍ⊗[ℚ] BC :=
  ((1 : E 0) ᵍ⊗ₜ[ℚ] (x 1 ᵍ⊗ₜ[ℚ] even)) * (x 0 ᵍ⊗ₜ[ℚ] (1 : B ᵍ⊗[ℚ] C))

private theorem leftCross_value : leftCross = -leftPure := by
  unfold leftCross
  rw [tmul_coe_mul_coe_tmul A B (1 : E 0) (odd 1) (odd 0) (1 : E 1)]
  simp [Units.neg_smul, GradedTensorProduct.tmul, TensorProduct.neg_tmul]

private theorem rightCross_value : rightCross = -rightPure := by
  let y : BC 1 := ⟨x 1 ᵍ⊗ₜ[ℚ] even, by
    have ht : even ∈ C 0 := by simp [C, GradedAlgebra.trivialGrading]
    simpa only [add_zero] using tmul_mem_grading B C (odd_mem 1) ht⟩
  unfold rightCross
  rw [tmul_coe_mul_coe_tmul A BC (1 : E 0) y (odd 0) (1 : B ᵍ⊗[ℚ] C)]
  simp [Units.neg_smul, y]

private theorem forwardValue : assoc leftPure = rightPure := by
  change parityAssocHom A B C hA hB hC leftPure = rightPure
  unfold parityAssocHom
  rw [parityLift_tmul, parityLift_tmul]
  change ((x 0 ᵍ⊗ₜ[ℚ] (1 : B ᵍ⊗[ℚ] C)) *
    includeRight A BC (x 1 ᵍ⊗ₜ[ℚ] (1 : ℚ × ℚ))) *
    includeRight A BC ((1 : E 1) ᵍ⊗ₜ[ℚ] even) = rightPure
  rw [mul_assoc, ← map_mul, tmul_one_mul_one_tmul]
  exact tmul_one_mul_one_tmul A BC (x 0) (x 1 ᵍ⊗ₜ[ℚ] even)

private theorem inverseValue : assoc.symm rightPure = leftPure := by
  change parityAssocInvHom A B C hA hB hC rightPure = leftPure
  unfold parityAssocInvHom
  rw [parityLift_tmul, parityLift_tmul]
  change includeLeft AB C (x 0 ᵍ⊗ₜ[ℚ] (1 : E 1)) *
    (includeLeft AB C ((1 : E 0) ᵍ⊗ₜ[ℚ] x 1) *
      ((1 : A ᵍ⊗[ℚ] B) ᵍ⊗ₜ[ℚ] even)) = leftPure
  rw [← mul_assoc, ← map_mul, tmul_one_mul_one_tmul]
  exact tmul_one_mul_one_tmul AB C (x 0 ᵍ⊗ₜ[ℚ] x 1) even

private def coefficient : (E 0 ⊗[ℚ] E 1) →ₗ[ℚ] ℚ := ((eb 0).tensorProduct (eb 1)).coord ({0}, {0})

private abbrev firstScalar := LinearMap.fst ℚ ℚ ℚ

private def readLeft : (AB ᵍ⊗[ℚ] C) →ₗ[ℚ] ℚ :=
  coefficient ∘ₗ (of ℚ A B).symm.toLinearMap ∘ₗ
    (TensorProduct.rid ℚ (A ᵍ⊗[ℚ] B)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id firstScalar ∘ₗ (of ℚ AB C).symm.toLinearMap

private def readRight : (A ᵍ⊗[ℚ] BC) →ₗ[ℚ] ℚ :=
  coefficient ∘ₗ TensorProduct.map LinearMap.id
    ((TensorProduct.rid ℚ (E 1)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id firstScalar ∘ₗ (of ℚ B C).symm.toLinearMap) ∘ₗ
        (of ℚ A BC).symm.toLinearMap

private theorem readLeft_pure : readLeft leftPure = 2 := by
  change coefficient ((of ℚ A B).symm
    (TensorProduct.rid ℚ (A ᵍ⊗[ℚ] B)
      (TensorProduct.map LinearMap.id firstScalar ((x 0 ᵍ⊗ₜ[ℚ] x 1) ⊗ₜ[ℚ] even)))) = 2
  rw [TensorProduct.map_tmul]
  change coefficient ((of ℚ A B).symm
    (TensorProduct.rid ℚ (A ᵍ⊗[ℚ] B) ((x 0 ᵍ⊗ₜ[ℚ] x 1) ⊗ₜ[ℚ] (2 : ℚ)))) = 2
  rw [TensorProduct.rid_tmul, LinearEquiv.map_smul, map_smul]
  simp [coefficient, GradedTensorProduct.tmul]

private theorem readRight_pure : readRight rightPure = 2 := by
  change coefficient (TensorProduct.map LinearMap.id
    ((TensorProduct.rid ℚ (E 1)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id firstScalar ∘ₗ (of ℚ B C).symm.toLinearMap)
        (x 0 ⊗ₜ[ℚ] (x 1 ᵍ⊗ₜ[ℚ] even))) = 2
  rw [TensorProduct.map_tmul]
  change coefficient (x 0 ⊗ₜ[ℚ] (TensorProduct.rid ℚ (E 1)
    (TensorProduct.map LinearMap.id firstScalar (x 1 ⊗ₜ[ℚ] even)))) = 2
  rw [TensorProduct.map_tmul]
  change coefficient (x 0 ⊗ₜ[ℚ] (TensorProduct.rid ℚ (E 1) (x 1 ⊗ₜ[ℚ] (2 : ℚ)))) = 2
  rw [TensorProduct.rid_tmul, TensorProduct.tmul_smul, map_smul]
  simp [coefficient]

-- The ordered factors give coefficient 2; reversing the two odd factors introduces a minus.
example : readRight (assoc leftPure) = 2 := by rw [forwardValue, readRight_pure]
example : readLeft (assoc.symm rightPure) = 2 := by rw [inverseValue, readLeft_pure]
example : readRight (assoc leftCross) = -2 := by
  rw [leftCross_value, map_neg, forwardValue, map_neg, readRight_pure]
example : readLeft (assoc.symm rightCross) = -2 := by
  rw [rightCross_value, map_neg, inverseValue, map_neg, readLeft_pure]

example : parityAssocHom A B C hA hB hC leftPure = rightPure :=
  parityAssocHom_tmul A B C hA hB hC _ _ _

example : parityAssocInvHom A B C hA hB hC rightPure = leftPure :=
  parityAssocInvHom_tmul A B C hA hB hC _ _ _

end MathlibExtTest.GradedTensorAssociator
