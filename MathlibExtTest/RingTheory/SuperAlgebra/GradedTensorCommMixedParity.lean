/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExtTest.RingTheory.SuperAlgebra.GradedTensorComm

/-! The Koszul swap preserves an even–odd coefficient and negates an odd–odd coefficient
in the same tensor. Both directions are evaluated on independently chosen inputs. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorCommMixedParity

open GradedTensorProduct
open MathlibExtTest.GradedTensorComm (E G eb e odd)

private theorem even_mem (n : ℕ) (s : Finset (Fin (n + 1))) (hs : s.card = 2) :
    eb n s ∈ G n 0 := by
  have cancel : ∀ x : E n, (2 : ℚ) • x = 0 → x = 0 := fun _ hx ↦
    (smul_eq_zero.mp hx).resolve_left (by decide)
  change eb n s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin (n + 1) → ℚ)) 0
  rw [CliffordAlgebra.evenOdd_eq_parityPiece _ cancel, AlgHom.mem_parityPiece_zero,
    ExteriorAlgebra.involute_basis, hs, show (-1 : ℚ) ^ (2 : ℕ) = 1 by decide, one_smul]

private def readAt (n m : ℕ) (s : Finset (Fin (n + 1))) (t : Finset (Fin (m + 1))) :
    (G n ᵍ⊗[ℚ] G m) →ₗ[ℚ] ℚ :=
  ((eb n).tensorProduct (eb m)).coord (s, t) ∘ₗ (of ℚ (G n) (G m)).symm.toLinearMap

private theorem read_pure (n m : ℕ) (s u : Finset (Fin (n + 1)))
    (t v : Finset (Fin (m + 1))) :
    readAt n m s t (eb n u ᵍ⊗ₜ[ℚ] eb m v) = if u = s ∧ v = t then 1 else 0 := by
  change ((eb n).tensorProduct (eb m)).repr (eb n u ⊗ₜ[ℚ] eb m v) (s, t) = _
  by_cases h₁ : u = s <;> by_cases h₂ : v = t <;> simp [h₁, h₂]

private theorem swap_even_odd (n m : ℕ) (s : Finset (Fin (n + 1))) (hs : s.card = 2)
    (j : Fin (m + 1)) :
    parityComm (G n) (G m) (eb n s ᵍ⊗ₜ[ℚ] e m j) = e m j ᵍ⊗ₜ[ℚ] eb n s := by
  let even : G n 0 := ⟨eb n s, even_mem n s hs⟩
  change comm (G n) (G m) (even ᵍ⊗ₜ[ℚ] odd m j) = _
  rw [comm_coe_tmul_coe, mul_zero, uzpow_zero, one_smul]

private theorem swap_odd_odd (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    parityComm (G n) (G m) (e n i ᵍ⊗ₜ[ℚ] e m j) =
      -(e m j ᵍ⊗ₜ[ℚ] e n i : G m ᵍ⊗[ℚ] G n) := by
  change comm (G n) (G m) (odd n i ᵍ⊗ₜ[ℚ] odd m j) = _
  rw [comm_coe_tmul_coe, one_mul, uzpow_one, Units.smul_def]
  simp

private abbrev pairA : Finset (Fin 2) := {0, 1}
private abbrev pairB : Finset (Fin 3) := {1, 2}

private def forwardInput : G 1 ᵍ⊗[ℚ] G 2 :=
  (2 : ℚ) • (eb 1 pairA ᵍ⊗ₜ[ℚ] e 2 2) + (3 : ℚ) • (e 1 0 ᵍ⊗ₜ[ℚ] e 2 1)

example :
    let out := parityComm (G 1) (G 2) forwardInput
    (readAt 2 1 {2} pairA out, readAt 2 1 {1} {0} out) = (2, -3) := by
  dsimp only
  have h : ({1} : Finset (Fin 3)) ≠ {2} := by decide
  simp only [forwardInput, map_add, map_smul, swap_even_odd 1 2 pairA (by decide),
    swap_odd_odd, map_neg, read_pure, smul_eq_mul]
  simp [h, Ne.symm h]

private def reverseInput : G 2 ᵍ⊗[ℚ] G 1 :=
  (5 : ℚ) • (eb 2 pairB ᵍ⊗ₜ[ℚ] e 1 1) + (7 : ℚ) • (e 2 0 ᵍ⊗ₜ[ℚ] e 1 1)

example :
    let out := parityComm (G 2) (G 1) reverseInput
    (readAt 1 2 {1} pairB out, readAt 1 2 {1} {0} out) = (5, -7) := by
  dsimp only
  have h : ({0} : Finset (Fin 3)) ≠ pairB := by decide
  simp only [reverseInput, map_add, map_smul, swap_even_odd 2 1 pairB (by decide),
    swap_odd_odd, map_neg, read_pure, smul_eq_mul]
  simp [h, Ne.symm h]

end MathlibExtTest.GradedTensorCommMixedParity
