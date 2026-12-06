/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatSharpness

/-!
The order-one and order-two factors have different truncation degrees. The concatenation
retains `X Y²`, so its coordinates cannot satisfy the order-two word `(0,1,1)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple HigherTupleConcatSharpness
open scoped CommRingObj RingObj

namespace HigherTupleConcatSharpnessTest

attribute [local instance] witnessRingObj

private abbrev R := WitnessRing 1 2
private abbrev jointTuple := joint 1 2

example : CharZero R := witnessCharZero 1 2

example : read 1 2 jointTuple 0 = first 1 2 ∧ read 1 2 jointTuple 1 = second 1 2 :=
  ⟨joint_read_first 1 2, joint_read_second 1 2⟩

example : read 1 2 jointTuple 0 ^ 2 = 0 := by
  rw [joint_read_first]
  exact first_pow_zero 1 2

example : read 1 2 jointTuple 1 ^ 3 = 0 := by
  rw [joint_read_second]
  exact second_pow_zero 1 2

example : read 1 2 jointTuple 0 * read 1 2 jointTuple 1 ^ 2 ≠ 0 := by
  simpa only [pow_one] using joint_mixed_top_ne_zero 1 2

example : ¬ ∃ x : 𝟙_ Type ⟶ higherInfinitesimalsTuple R 2 2,
    ∀ i, read 1 2 x i = read 1 2 jointTuple i := joint_not_lower 1 2 (by decide) (by decide)

example (x : 𝟙_ Type ⟶ higherInfinitesimalsTuple R 2 2)
    (h : read 1 2 x 0 = read 1 2 jointTuple 0) : read 1 2 x 1 ≠ read 1 2 jointTuple 1 := by
  intro h'
  let word : Fin 3 → Fin 2 := ![0, 1, 1]
  have hz := congrArg (evalUnit 1 2) (prod_coord R 2 2 x word)
  rw [map_prod, map_zero, Fin.prod_univ_three] at hz
  change read 1 2 x 0 * read 1 2 x 1 * read 1 2 x 1 = 0 at hz
  rw [h, h', mul_assoc, ← pow_two] at hz
  exact joint_mixed_top_ne_zero 1 2 (by simpa only [pow_one] using hz)

open scoped TensorProduct

private abbrev Xq : Polynomial ℚ := Polynomial.X

private def leftCoeff : Trunc 1 →ₗ[ℚ] ℚ :=
  (Polynomial.lcoeff ℚ 1).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow 2))

private def rightCoeff : Trunc 2 →ₗ[ℚ] ℚ :=
  (Polynomial.lcoeff ℚ 2).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow 3))

private def mixedCoeff : R →ₗ[ℚ] ℚ :=
  (LinearMap.mul' ℚ ℚ).comp (TensorProduct.map leftCoeff rightCoeff)

private theorem leftCoeff_root : leftCoeff (AdjoinRoot.root (Xq ^ 2)) = 1 := by
  change ((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow 2))
    (AdjoinRoot.mk (Xq ^ 2) Xq)).coeff 1 = 1
  have h : Xq %ₘ (Xq ^ 2) = Xq :=
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow 2)).2 (by simp)
  rw [AdjoinRoot.modByMonicHom_mk, h]
  simp

private theorem rightCoeff_root_sq : rightCoeff (AdjoinRoot.root (Xq ^ 3) ^ 2) = 1 := by
  change rightCoeff ((AdjoinRoot.mk (Xq ^ 3) Xq) ^ 2) = 1
  rw [← map_pow]
  change ((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow 3))
    (AdjoinRoot.mk (Xq ^ 3) (Xq ^ 2))).coeff 2 = 1
  have h : (Xq ^ 2) %ₘ (Xq ^ 3) = Xq ^ 2 :=
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow 3)).2 (by
      simp
      decide)
  rw [AdjoinRoot.modByMonicHom_mk, h]
  simp

/-- Extracting the bidegree-`(1,2)` coefficient of the concatenated coordinates gives one. -/
example : mixedCoeff (read 1 2 jointTuple 0 * read 1 2 jointTuple 1 ^ 2) = 1 := by
  rw [joint_read_first, joint_read_second]
  have h : first 1 2 * second 1 2 ^ 2 =
      AdjoinRoot.root (Xq ^ 2) ⊗ₜ[ℚ] (AdjoinRoot.root (Xq ^ 3) ^ 2) := by
    rw [first, second, ← map_pow, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  rw [h]
  simp only [mixedCoeff, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    leftCoeff_root, rightCoeff_root_sq, mul_one]

end HigherTupleConcatSharpnessTest
