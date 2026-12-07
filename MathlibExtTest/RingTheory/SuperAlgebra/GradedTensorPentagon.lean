/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.GradedTensorPentagon
import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociator
import all MathlibExtTest.RingTheory.SuperAlgebra.GradedTensorAssociator
import Mathlib.Tactic.NormNum

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorPentagon

open GradedTensorProduct
open MathlibExtTest.GradedTensorAssociator (E G eb x odd)

private abbrev A := G 0
private abbrev B := G 1
private abbrev C := GradedAlgebra.trivialGrading ℚ (ℚ × ℚ)
private abbrev D := GradedAlgebra.trivialGrading ℚ ℚ
private abbrev evenC : ℚ × ℚ := (2, 0)

example : evenC ∈ C 0 ∧ (3 : ℚ) ∈ D 0 := by
  simp [C, D, GradedAlgebra.trivialGrading]
private abbrev AB := grading A B
private abbrev BC := grading B C
private abbrev CD := grading C D
private abbrev ABC := grading AB C
private abbrev BCD := grading B CD

private theorem hA : GradedAlgebra.IsSupercommutative A :=
  ExteriorAlgebra.evenOdd_isSupercommutative
private theorem hB : GradedAlgebra.IsSupercommutative B :=
  ExteriorAlgebra.evenOdd_isSupercommutative
private theorem hC : GradedAlgebra.IsSupercommutative C := by
  intro i j a b ha hb
  exact GradedAlgebra.trivialGrading_sign ha hb
private theorem hD : GradedAlgebra.IsSupercommutative D := by
  intro i j a b ha hb
  exact GradedAlgebra.trivialGrading_sign ha hb
private theorem hAB : GradedAlgebra.IsSupercommutative AB := totalSupercomm A B hA hB
private theorem hBC : GradedAlgebra.IsSupercommutative BC := totalSupercomm B C hB hC
private theorem hCD : GradedAlgebra.IsSupercommutative CD := totalSupercomm C D hC hD

private abbrev short : (ABC ᵍ⊗[ℚ] D) →ₐ[ℚ] (A ᵍ⊗[ℚ] BCD) :=
  (parityAssoc A B CD hA hB hCD).toAlgHom.comp (parityAssoc AB C D hAB hC hD).toAlgHom

private abbrev long : (ABC ᵍ⊗[ℚ] D) →ₐ[ℚ] (A ᵍ⊗[ℚ] BCD) :=
  (map (GradedAlgHom.id ℚ A) (parityAssocHom B C D hB hC hD)).comp
    ((parityAssoc A BC D hA hBC hD).toAlgHom.comp
      (map (parityAssocHom A B C hA hB hC) (GradedAlgHom.id ℚ D)))

private abbrev input : ABC ᵍ⊗[ℚ] D :=
  ((x 0 ᵍ⊗ₜ[ℚ] x 1) ᵍ⊗ₜ[ℚ] evenC) ᵍ⊗ₜ[ℚ] (3 : ℚ)

private abbrev output : A ᵍ⊗[ℚ] BCD :=
  x 0 ᵍ⊗ₜ[ℚ] (x 1 ᵍ⊗ₜ[ℚ] (evenC ᵍ⊗ₜ[ℚ] (3 : ℚ)))

private theorem short_value : short input = output := by
  change parityAssocHom A B CD hA hB hCD (parityAssocHom AB C D hAB hC hD input) = output
  rw [parityAssocHom_tmul, parityAssocHom_tmul]

private theorem long_value : long input = output := by
  change map (GradedAlgHom.id ℚ A) (parityAssocHom B C D hB hC hD)
    (parityAssocHom A BC D hA hBC hD
      (map (parityAssocHom A B C hA hB hC) (GradedAlgHom.id ℚ D) input)) = output
  simp only [input, map_tmul, GradedAlgHom.id_apply, parityAssocHom_tmul]

private abbrev crossedAB : A ᵍ⊗[ℚ] B :=
  ((1 : E 0) ᵍ⊗ₜ[ℚ] x 1) * (x 0 ᵍ⊗ₜ[ℚ] (1 : E 1))

private abbrev crossed : ABC ᵍ⊗[ℚ] D :=
  (crossedAB ᵍ⊗ₜ[ℚ] evenC) ᵍ⊗ₜ[ℚ] (3 : ℚ)

private theorem crossed_value : crossed = -input := by
  change (((((1 : E 0) ᵍ⊗ₜ[ℚ] x 1) * (x 0 ᵍ⊗ₜ[ℚ] (1 : E 1)) : A ᵍ⊗[ℚ] B)
    ᵍ⊗ₜ[ℚ] evenC) ᵍ⊗ₜ[ℚ] (3 : ℚ) : ABC ᵍ⊗[ℚ] D) = _
  rw [tmul_coe_mul_coe_tmul A B (1 : E 0) (odd 1) (odd 0) (1 : E 1)]
  simp [Units.neg_smul, GradedTensorProduct.tmul, TensorProduct.neg_tmul]

private abbrev firstScalar := LinearMap.fst ℚ ℚ ℚ

private def scalarProduct : (C ᵍ⊗[ℚ] D) →ₗ[ℚ] ℚ :=
  (TensorProduct.rid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map firstScalar LinearMap.id ∘ₗ
    (of ℚ C D).symm.toLinearMap

private def tail : (B ᵍ⊗[ℚ] CD) →ₗ[ℚ] E 1 :=
  (TensorProduct.rid ℚ (E 1)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id scalarProduct ∘ₗ (of ℚ B CD).symm.toLinearMap

private def coefficient : (E 0 ⊗[ℚ] E 1) →ₗ[ℚ] ℚ :=
  ((eb 0).tensorProduct (eb 1)).coord ({0}, {0})

private def readFinal : (A ᵍ⊗[ℚ] BCD) →ₗ[ℚ] ℚ :=
  coefficient ∘ₗ TensorProduct.map LinearMap.id tail ∘ₗ (of ℚ A BCD).symm.toLinearMap

private theorem output_value : readFinal output = 6 := by
  have evenProduct : scalarProduct (evenC ᵍ⊗ₜ[ℚ] (3 : ℚ)) = 6 := by
    change TensorProduct.rid ℚ ℚ (TensorProduct.map firstScalar LinearMap.id
      (evenC ⊗ₜ[ℚ] (3 : ℚ))) = 6
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change TensorProduct.rid ℚ ℚ ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) = 6
    rw [TensorProduct.rid_tmul]
    norm_num [smul_eq_mul]
  have tailValue : tail (x 1 ᵍ⊗ₜ[ℚ] (evenC ᵍ⊗ₜ[ℚ] (3 : ℚ))) = (6 : ℚ) • x 1 := by
    change TensorProduct.rid ℚ (E 1) (TensorProduct.map LinearMap.id scalarProduct
      (x 1 ⊗ₜ[ℚ] ((evenC ᵍ⊗ₜ[ℚ] (3 : ℚ)) : C ᵍ⊗[ℚ] D))) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply, evenProduct, TensorProduct.rid_tmul]
  change coefficient (TensorProduct.map LinearMap.id tail
    (x 0 ⊗ₜ[ℚ] ((x 1 ᵍ⊗ₜ[ℚ] (evenC ᵍ⊗ₜ[ℚ] (3 : ℚ))) : B ᵍ⊗[ℚ] CD))) = 6
  rw [TensorProduct.map_tmul, LinearMap.id_apply, tailValue, TensorProduct.tmul_smul, map_smul]
  simp [coefficient]

-- The two paths separately read the even coefficient and retain the odd crossing sign.
example : readFinal (short input) = 6 := by rw [short_value, output_value]
example : readFinal (long input) = 6 := by rw [long_value, output_value]
example : readFinal (short crossed) = -6 := by
  rw [crossed_value, map_neg, short_value, map_neg, output_value]
example : readFinal (long crossed) = -6 := by
  rw [crossed_value, map_neg, long_value, map_neg, output_value]

example : short = long := parityAssoc_pentagon A B C D hA hB hC hD hAB hBC hCD

end MathlibExtTest.GradedTensorPentagon
