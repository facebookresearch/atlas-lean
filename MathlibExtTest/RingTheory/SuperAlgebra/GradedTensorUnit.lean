/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorUnit
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import Mathlib.LinearAlgebra.StdBasis

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorUnit

open GradedTensorProduct

private abbrev V := Fin 1 → ℚ
private abbrev E := ExteriorAlgebra ℚ V
private abbrev G := CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ V)
private abbrev S := GradedAlgebra.trivialGrading ℚ ℚ
private abbrev basis := (Pi.basisFun ℚ (Fin 1)).ExteriorAlgebra
private abbrev odd := basis ({0} : Finset (Fin 1))

private theorem odd_mem : odd ∈ G 1 := by
  let b := Pi.basisFun ℚ (Fin 1)
  have hcard : ({0} : Finset (Fin 1)).card = 1 := Finset.card_singleton 0
  have h0 : ({0} : Finset (Fin 1)).orderEmbOfFin hcard 0 = 0 :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {0} hcard 0)
  have hx : odd = CliffordAlgebra.ι (0 : QuadraticForm ℚ V) (b 0) := by
    change b.ExteriorAlgebra {0} = _
    rw [ExteriorAlgebra.basis_apply_ofCard b hcard]
    simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_apply, h0, ExteriorAlgebra.ι]
  rw [hx]
  exact CliffordAlgebra.ι_mem_evenOdd_one _ _

private theorem signLaw : GradedAlgebra.IsSupercommutative G :=
  ExteriorAlgebra.evenOdd_isSupercommutative

private abbrev left := parityLeftUnit G signLaw
private abbrev right := parityRightUnit G signLaw
private abbrev scaled : E := (3 : ℚ) • odd
private abbrev coeff : E →ₗ[ℚ] ℚ := basis.coord {0}

private theorem coeff_scaled : coeff scaled = 3 := by
  change coeff ((3 : ℚ) • odd) = 3
  rw [map_smul]
  simp [coeff]

-- Removing the scalar factor is evaluated through the old graded lift, in both orders.
example : coeff (left ((3 : ℚ) ᵍ⊗ₜ[ℚ] odd)) = 3 := by
  change coeff (parityLeftUnitHom G signLaw ((3 : ℚ) ᵍ⊗ₜ[ℚ] odd)) = 3
  unfold parityLeftUnitHom
  rw [parityLift_tmul]
  change coeff (algebraMap ℚ E 3 * odd) = 3
  rw [← Algebra.smul_def, coeff_scaled]

example : coeff (right (odd ᵍ⊗ₜ[ℚ] (3 : ℚ))) = 3 := by
  change coeff (parityRightUnitHom G signLaw (odd ᵍ⊗ₜ[ℚ] (3 : ℚ))) = 3
  unfold parityRightUnitHom
  rw [parityLift_tmul]
  change coeff (odd * algebraMap ℚ E 3) = 3
  rw [← Algebra.commutes (3 : ℚ) odd, ← Algebra.smul_def, coeff_scaled]

private def readLeft : (S ᵍ⊗[ℚ] G) →ₗ[ℚ] ℚ :=
  coeff ∘ₗ (TensorProduct.lid ℚ E).toLinearMap ∘ₗ (of ℚ S G).symm.toLinearMap

private def readRight : (G ᵍ⊗[ℚ] S) →ₗ[ℚ] ℚ :=
  coeff ∘ₗ (TensorProduct.rid ℚ E).toLinearMap ∘ₗ (of ℚ G S).symm.toLinearMap

private theorem left_odd : left.symm scaled ∈ grading S G 1 := by
  change (parityIncludeRight S G) scaled ∈ grading S G 1
  exact (parityIncludeRight S G).map_mem ((G 1).smul_mem 3 odd_mem)

private theorem right_odd : right.symm scaled ∈ grading G S 1 := by
  change (parityIncludeLeft G S) scaled ∈ grading G S 1
  exact (parityIncludeLeft G S).map_mem ((G 1).smul_mem 3 odd_mem)

-- Insertion uses the original inclusions; the native odd projections retain the coefficient.
example : readLeft (GradedAlgebra.proj (grading S G) 1 (left.symm scaled)) = 3 := by
  have hproj : GradedAlgebra.proj (grading S G) 1 (left.symm scaled) = left.symm scaled := by
    simpa only [GradedAlgebra.proj_apply] using
      DirectSum.decompose_of_mem_same (grading S G) left_odd
  rw [hproj]
  change coeff (TensorProduct.lid ℚ E ((1 : ℚ) ⊗ₜ[ℚ] scaled)) = 3
  rw [TensorProduct.lid_tmul, one_smul, coeff_scaled]

example : readRight (GradedAlgebra.proj (grading G S) 1 (right.symm scaled)) = 3 := by
  have hproj : GradedAlgebra.proj (grading G S) 1 (right.symm scaled) = right.symm scaled := by
    simpa only [GradedAlgebra.proj_apply] using
      DirectSum.decompose_of_mem_same (grading G S) right_odd
  rw [hproj]
  change coeff (TensorProduct.rid ℚ E (scaled ⊗ₜ[ℚ] (1 : ℚ))) = 3
  rw [TensorProduct.rid_tmul, one_smul, coeff_scaled]

example : left ((3 : ℚ) ᵍ⊗ₜ[ℚ] odd) = scaled := parityLeftUnit_tmul G signLaw 3 odd
example : right (odd ᵍ⊗ₜ[ℚ] (3 : ℚ)) = scaled := parityRightUnit_tmul G signLaw odd 3
example : left.symm scaled = (1 : ℚ) ᵍ⊗ₜ[ℚ] scaled := parityLeftUnit_symm_apply G signLaw scaled
example : right.symm scaled = scaled ᵍ⊗ₜ[ℚ] (1 : ℚ) := parityRightUnit_symm_apply G signLaw scaled

end MathlibExtTest.GradedTensorUnit
