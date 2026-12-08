/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExtTest.RingTheory.SuperAlgebra.GradedTensorAssociator
import Mathlib.Tactic.NormNum

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorAssociatorMultiplication

open GradedTensorProduct
open MathlibExtTest.GradedTensorAssociator (E A B C AB BC eb x odd odd_mem assoc hA hB hC)

private abbrev P := ℚ × ℚ
private abbrev s : P := (2, 3)
private abbrev t : P := (5, 7)

private def asEven (c : P) : C 0 := ⟨c, by simp [C, GradedAlgebra.trivialGrading]⟩

private def leftOdd : AB 1 :=
  ⟨x 0 ᵍ⊗ₜ[ℚ] (1 : E 1), by
    simpa only [add_zero] using tmul_mem_grading A B (odd_mem 0) (SetLike.one_mem_graded B)⟩

private def rightOdd : AB 1 :=
  ⟨(1 : E 0) ᵍ⊗ₜ[ℚ] x 1, by
    simpa only [zero_add] using tmul_mem_grading A B (SetLike.one_mem_graded A) (odd_mem 1)⟩

private def tailOdd : BC 1 :=
  ⟨x 1 ᵍ⊗ₜ[ℚ] s, by
    have hs : s ∈ C 0 := (asEven s).property
    simpa only [add_zero] using tmul_mem_grading B C (odd_mem 1) hs⟩

private def tailEven : BC 0 :=
  ⟨(1 : E 1) ᵍ⊗ₜ[ℚ] t, tmul_mem_grading B C (SetLike.one_mem_graded B) (asEven t).property⟩

private abbrev u : AB ᵍ⊗[ℚ] C := ((1 : E 0) ᵍ⊗ₜ[ℚ] x 1) ᵍ⊗ₜ[ℚ] s
private abbrev v : AB ᵍ⊗[ℚ] C := (x 0 ᵍ⊗ₜ[ℚ] (1 : E 1)) ᵍ⊗ₜ[ℚ] t
private abbrev leftTriple (c : P) : AB ᵍ⊗[ℚ] C := (x 0 ᵍ⊗ₜ[ℚ] x 1) ᵍ⊗ₜ[ℚ] c
private abbrev rightTriple (c : P) : A ᵍ⊗[ℚ] BC := x 0 ᵍ⊗ₜ[ℚ] (x 1 ᵍ⊗ₜ[ℚ] c)

private theorem assoc_pure (a : E 0) (b : E 1) (c : P) :
    assoc ((a ᵍ⊗ₜ[ℚ] b) ᵍ⊗ₜ[ℚ] c) = a ᵍ⊗ₜ[ℚ] (b ᵍ⊗ₜ[ℚ] c) :=
  parityAssocHom_tmul A B C hA hB hC a b c

private theorem left_uv : u * v = -leftTriple (s * t) := by
  change ((rightOdd : A ᵍ⊗[ℚ] B) ᵍ⊗ₜ[ℚ] (asEven s : P)) *
    ((leftOdd : A ᵍ⊗[ℚ] B) ᵍ⊗ₜ[ℚ] t) = _
  rw [tmul_zero_coe_mul_coe_tmul AB C _ (asEven s) leftOdd t]
  change ((((1 : E 0) ᵍ⊗ₜ[ℚ] x 1) * (x 0 ᵍ⊗ₜ[ℚ] (1 : E 1)) : A ᵍ⊗[ℚ] B)
    ᵍ⊗ₜ[ℚ] (s * t)) = _
  rw [tmul_coe_mul_coe_tmul A B 1 (odd 1) (odd 0) 1]
  simp [Units.neg_smul, GradedTensorProduct.tmul, TensorProduct.neg_tmul]

private theorem left_vu : v * u = leftTriple (t * s) := by
  change ((leftOdd : A ᵍ⊗[ℚ] B) ᵍ⊗ₜ[ℚ] (asEven t : P)) *
    ((rightOdd : A ᵍ⊗[ℚ] B) ᵍ⊗ₜ[ℚ] s) = _
  rw [tmul_zero_coe_mul_coe_tmul AB C _ (asEven t) rightOdd s]
  change ((((x 0 ᵍ⊗ₜ[ℚ] (1 : E 1)) * ((1 : E 0) ᵍ⊗ₜ[ℚ] x 1)) : A ᵍ⊗[ℚ] B)
    ᵍ⊗ₜ[ℚ] (t * s)) = _
  rw [tmul_one_mul_one_tmul]

private theorem right_uv : assoc u * assoc v = -rightTriple (s * t) := by
  rw [assoc_pure, assoc_pure]
  change ((1 : E 0) ᵍ⊗ₜ[ℚ] (tailOdd : B ᵍ⊗[ℚ] C)) *
    ((odd 0 : E 0) ᵍ⊗ₜ[ℚ] (tailEven : B ᵍ⊗[ℚ] C)) = _
  rw [tmul_coe_mul_coe_tmul A BC 1 tailOdd (odd 0) _]
  have h : (tailOdd : B ᵍ⊗[ℚ] C) * (tailEven : B ᵍ⊗[ℚ] C) = x 1 ᵍ⊗ₜ[ℚ] (s * t) := by
    change (x 1 ᵍ⊗ₜ[ℚ] (asEven s : P)) * ((1 : E 1) ᵍ⊗ₜ[ℚ] t) = _
    rw [tmul_coe_mul_one_tmul B C (x 1) (asEven s) t]
    rfl
  rw [h]
  simp [Units.neg_smul]

private theorem right_vu : assoc v * assoc u = rightTriple (t * s) := by
  rw [assoc_pure, assoc_pure]
  change (x 0 ᵍ⊗ₜ[ℚ] (tailEven : B ᵍ⊗[ℚ] C)) *
    ((1 : E 0) ᵍ⊗ₜ[ℚ] (tailOdd : B ᵍ⊗[ℚ] C)) = _
  rw [tmul_coe_mul_one_tmul A BC (x 0) tailEven _]
  have h : (tailEven : B ᵍ⊗[ℚ] C) * (tailOdd : B ᵍ⊗[ℚ] C) = x 1 ᵍ⊗ₜ[ℚ] (t * s) := by
    change ((1 : E 1) ᵍ⊗ₜ[ℚ] (asEven t : P)) * (x 1 ᵍ⊗ₜ[ℚ] s) = _
    rw [tmul_zero_coe_mul_coe_tmul B C 1 (asEven t) (odd 1) s, one_mul]
    rfl
  rw [h]

private def readTriple (i : Fin 2) (p : P →ₗ[ℚ] ℚ) : (A ᵍ⊗[ℚ] BC) →ₗ[ℚ] ℚ :=
  ((eb 0).tensorProduct (eb 1)).coord ({0}, {i}) ∘ₗ TensorProduct.map LinearMap.id
    ((TensorProduct.rid ℚ (E 1)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id p ∘ₗ (of ℚ B C).symm.toLinearMap) ∘ₗ
        (of ℚ A BC).symm.toLinearMap

private theorem read_pure (i : Fin 2) (p : P →ₗ[ℚ] ℚ) (c : P) :
    readTriple i p (rightTriple c) = if i = 0 then p c else 0 := by
  change ((eb 0).tensorProduct (eb 1)).coord ({0}, {i}) (TensorProduct.map LinearMap.id
    ((TensorProduct.rid ℚ (E 1)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id p ∘ₗ (of ℚ B C).symm.toLinearMap)
        (x 0 ⊗ₜ[ℚ] (x 1 ᵍ⊗ₜ[ℚ] c))) = _
  rw [TensorProduct.map_tmul]
  change ((eb 0).tensorProduct (eb 1)).coord ({0}, {i})
    (x 0 ⊗ₜ[ℚ] (TensorProduct.rid ℚ (E 1) (TensorProduct.map LinearMap.id p (x 1 ⊗ₜ[ℚ] c)))) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
    TensorProduct.tmul_smul, map_smul]
  fin_cases i <;> simp

private abbrev reads (z : A ᵍ⊗[ℚ] BC) :=
  (readTriple 0 (LinearMap.fst ℚ ℚ ℚ) z, readTriple 0 (LinearMap.snd ℚ ℚ ℚ) z)

private abbrev alternate (z : A ᵍ⊗[ℚ] BC) := readTriple 1 (LinearMap.fst ℚ ℚ ℚ) z

-- The two paths each cross the odd factors once, with two independent even coordinates.
example : reads (assoc (u * v)) = (-10, -21) := by
  rw [left_uv, map_neg, assoc_pure]
  simp only [reads, map_neg, read_pure]
  change (-((2 : ℚ) * 5), -((3 : ℚ) * 7)) = (-10, -21)
  norm_num

example : reads (assoc u * assoc v) = (-10, -21) := by
  rw [right_uv]
  simp only [reads, map_neg, read_pure]
  change (-((2 : ℚ) * 5), -((3 : ℚ) * 7)) = (-10, -21)
  norm_num

-- The reversed multiplication has the same support but no odd crossing.
example : reads (assoc (v * u)) = (10, 21) := by
  rw [left_vu, assoc_pure]
  simp only [reads, read_pure]
  change ((5 : ℚ) * 2, (7 : ℚ) * 3) = (10, 21)
  norm_num

example : reads (assoc v * assoc u) = (10, 21) := by
  rw [right_vu]
  simp only [reads, read_pure]
  change ((5 : ℚ) * 2, (7 : ℚ) * 3) = (10, 21)
  norm_num

-- Neither path populates the alternate singleton of the two-generator factor.
example : (alternate (assoc (u * v)), alternate (assoc u * assoc v)) = (0, 0) := by
  rw [left_uv, map_neg, assoc_pure, right_uv]
  simp [alternate, read_pure]

example : (alternate (assoc (v * u)), alternate (assoc v * assoc u)) = (0, 0) := by
  rw [left_vu, assoc_pure, right_vu]
  simp [alternate, read_pure]

end MathlibExtTest.GradedTensorAssociatorMultiplication
