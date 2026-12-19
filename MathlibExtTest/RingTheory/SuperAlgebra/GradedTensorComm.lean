/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.GradedTensorComm
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorComm

open GradedTensorProduct

private abbrev E (n : ℕ) := ExteriorAlgebra ℚ (Fin (n + 1) → ℚ)
private abbrev G (n : ℕ) := CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin (n + 1) → ℚ))
private abbrev eb (n : ℕ) := (Pi.basisFun ℚ (Fin (n + 1))).ExteriorAlgebra
private abbrev e (n : ℕ) (i : Fin (n + 1)) : E n := eb n {i}

private theorem odd_mem (n : ℕ) (i : Fin (n + 1)) : e n i ∈ G n 1 := by
  let b := Pi.basisFun ℚ (Fin (n + 1))
  have hcard : ({i} : Finset (Fin (n + 1))).card = 1 := Finset.card_singleton i
  have hi : ({i} : Finset (Fin (n + 1))).orderEmbOfFin hcard 0 = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} hcard 0)
  have hx : e n i = CliffordAlgebra.ι (0 : QuadraticForm ℚ (Fin (n + 1) → ℚ)) (b i) := by
    change b.ExteriorAlgebra {i} = _
    rw [ExteriorAlgebra.basis_apply_ofCard b hcard]
    simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_apply, hi, ExteriorAlgebra.ι]
  rw [hx]
  exact CliffordAlgebra.ι_mem_evenOdd_one _ _

private abbrev odd (n : ℕ) (i : Fin (n + 1)) : G n 1 := ⟨e n i, odd_mem n i⟩
private abbrev A := G 0
private abbrev B := G 1
private abbrev S := GradedAlgebra.trivialGrading ℚ ℚ
private abbrev oddInput : A ᵍ⊗[ℚ] B := e 0 0 ᵍ⊗ₜ[ℚ] e 1 1
private abbrev swapped : B ᵍ⊗[ℚ] A := e 1 1 ᵍ⊗ₜ[ℚ] e 0 0
private abbrev mixedInput : A ᵍ⊗[ℚ] S := e 0 0 ᵍ⊗ₜ[ℚ] (3 : ℚ)
private abbrev swappedMixed : S ᵍ⊗[ℚ] A := (3 : ℚ) ᵍ⊗ₜ[ℚ] e 0 0
private theorem three_even : (3 : ℚ) ∈ S 0 := by simp [S, GradedAlgebra.trivialGrading]

private theorem oddValue : parityComm A B oddInput = -swapped := by
  change comm A B (odd 0 0 ᵍ⊗ₜ[ℚ] odd 1 1) = _
  rw [comm_coe_tmul_coe, one_mul, uzpow_one, Units.smul_def]
  simp

private theorem mixedValue : parityComm A S mixedInput = swappedMixed := by
  let s : S 0 := ⟨3, three_even⟩
  change comm A S (odd 0 0 ᵍ⊗ₜ[ℚ] s) = _
  rw [comm_coe_tmul_coe, zero_mul, uzpow_zero, one_smul]

private def readOdd (i : Fin 2) : (B ᵍ⊗[ℚ] A) →ₗ[ℚ] ℚ :=
  ((eb 1).tensorProduct (eb 0)).coord ({i}, {0}) ∘ₗ (of ℚ B A).symm.toLinearMap

private def readMixed : (S ᵍ⊗[ℚ] A) →ₗ[ℚ] ℚ :=
  (eb 0).coord {0} ∘ₗ (TensorProduct.lid ℚ (E 0)).toLinearMap ∘ₗ (of ℚ S A).symm.toLinearMap

-- The odd–odd swap has negative coefficient on the intended singleton and zero on the other.
example : (readOdd 1 (parityComm A B oddInput), readOdd 0 (parityComm A B oddInput)) =
    (-1, 0) := by
  rw [oddValue, map_neg, map_neg]
  change (-((eb 1).tensorProduct (eb 0)).repr (e 1 1 ⊗ₜ[ℚ] e 0 0) ({1}, {0}),
    -((eb 1).tensorProduct (eb 0)).repr (e 1 1 ⊗ₜ[ℚ] e 0 0) ({0}, {0})) = (-1, 0)
  have h : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  simp [h]

-- The mixed-parity swap does not change the sign.
example : readMixed (parityComm A S mixedInput) = 3 := by
  rw [mixedValue]
  change ((eb 0).coord {0}) (TensorProduct.lid ℚ (E 0) ((3 : ℚ) ⊗ₜ[ℚ] e 0 0)) = 3
  rw [TensorProduct.lid_tmul, map_smul]
  simp

-- The calculated outputs occupy the original total even and odd components, respectively.
example : parityComm A B oddInput ∈ grading B A 0 := by
  rw [oddValue]
  exact (grading B A 0).neg_mem (tmul_mem_grading B A (odd_mem 1 1) (odd_mem 0 0))

example : parityComm A S mixedInput ∈ grading S A 1 := by
  rw [mixedValue]
  simpa only [zero_add] using tmul_mem_grading S A three_even (odd_mem 0 0)

example : (parityComm A B).toAlgHom = (comm A B).toAlgHom := rfl

example : parityComm A S mixedInput ∈ grading S A 1 := by
  apply (parityComm A S).map_mem
  simpa only [add_zero] using tmul_mem_grading A S (odd_mem 0 0) three_even

end MathlibExtTest.GradedTensorComm
