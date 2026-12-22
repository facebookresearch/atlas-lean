/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.DividedPowerAlgebra.DigitFactors.Integral
import Mathlib.Tactic

/-!
# Importing clients for the prime-digit generators and the two coproducts
-/

noncomputable section
open DividedPowerDigits DividedPowerAlgebra Finsupp TensorProduct
open scoped TensorProduct
namespace DigitFactorTests

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example (i : ℕ) : presentation 3 (x 3 i) = dp (ZMod 3) (3 ^ i) (1 : ZMod 3) :=
  presentation_x ..

example : (presentation 3).symm (c 3 5) = word 3 (x 3) 0 5 := presentation_c ..

-- A nontrivial digit factorial is visible at an odd prime.
example : gen 3 1 ^ 2 = 2 * c 3 6 := by
  simpa [Nat.factorial] using gen_pow 3 1 2

-- Digits 2 and 1 give index 5, with the unnormalized coefficient 2 rather than 1.
example : read 3 5 (gen 3 0 ^ 2 * gen 3 1) = 2 := by
  have e : gen 3 0 ^ 2 = (2 : ℕ) • c 3 2 := by
    simpa [Nat.factorial, two_nsmul, two_mul] using gen_pow 3 0 2
  rw [e, smul_mul_assoc]
  have h : c 3 2 * gen 3 1 = (2 + 3).choose 2 • c 3 5 := dp_mul
  rw [h, map_nsmul, map_nsmul, read_c]; decide

example : gen 3 1 ^ 2 ≠ 0 ∧ gen 3 1 ^ 3 = 0 :=
  ⟨fun e => (by decide : ¬3 ≤ 2) ((exact_height 3 1 2).mp e), gen_nil 3 1⟩

example : gen 5 2 ^ 4 ≠ 0 ∧ gen 5 2 ^ 5 = 0 :=
  ⟨fun e => (by decide : ¬5 ≤ 4) ((exact_height 5 2 4).mp e), gen_nil 5 2⟩

example : probe 2 1 1 (diagonal 2 (gen 2 1)) = 1 := by
  rw [probe_diagonal]; exact (read_c 2 2 2).trans (ite_eq_left rfl)

example : probe 3 1 8 (diagonal 3 (gen 3 2)) = 1 := by
  rw [probe_diagonal]; exact (read_c 3 9 9).trans (ite_eq_left rfl)

example : ¬IsPrimitive 5 (gen 5 3) := higher_not_primitive 5 2

example : IsPrimitive 3 (2 • c 3 1) :=
  (primitive_iff 3 _).mpr ⟨2, by simp [two_smul]⟩

example (i : ℕ) : primitiveDiagonal 3 (x 3 i) =
    (x 3 i ⊗ₜ[ZMod 3] (1 : T 3)) + ((1 : T 3) ⊗ₜ[ZMod 3] x 3 i) := primitiveDiagonal_x ..

example (e : T 3 ≃ₐ[ZMod 3] D 3) : (diagonal 3).comp e.toAlgHom ≠
    (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp (primitiveDiagonal 3) :=
  no_intertwiner 3 e

example {B : Type*} [CommRing B] [Algebra (ZMod 5) B] (fs : ℕ → (Factor 5 →ₐ[ZMod 5] B))
    (k : ℕ) : ((factorMaps 5).symm fs).comp (leg 5 k) = fs k :=
  congrFun ((factorMaps 5).apply_symm_apply fs) k

-- Mixed exponents 2 and 1 survive modulo 3; an exponent 3 already vanishes integrally modulo 3.
private def good : ℕ →₀ ℕ := single 0 2 + single 1 1
private def bad : ℕ →₀ ℕ := single 0 2 + single 1 3

example : ¬(3 : Integral) ∣ (∏ i ∈ good.support, integralGen 3 i ^ good i) := by
  intro h; obtain ⟨i, hi⟩ := (integral_divisibility 3 good).mp h
  by_cases h : i = 0
  · subst i; simp [good] at hi
  · by_cases k : i = 1
    · subst i; simp [good] at hi
    · simp [good, Ne.symm h, Ne.symm k] at hi

example : (3 : Integral) ∣ (∏ i ∈ bad.support, integralGen 3 i ^ bad i) := by
  exact (integral_divisibility 3 bad).mpr ⟨1, by simp [bad]⟩

end DigitFactorTests
