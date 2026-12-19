/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.HopfAlgebra.PrimitivePowers.ScalarEvaluation
import Mathlib.Tactic

open Polynomial Polynomial.PrimitivePowers
open scoped TensorProduct
noncomputable section
namespace PrimitivePowerTests

example (p : ℕ) [Fact p.Prime] (a : ℕ →₀ ZMod p) (i : ℕ) :
    (assemble p a).coeff (p ^ i) = a i := assemble_coeff ..
example (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    Bialgebra.IsPrimitiveElem (ZMod p) (rankOne (ZMod p) f) ↔
      ∃! a : ℕ →₀ ZMod p, a.sum (fun i c => C c * X ^ (p ^ i)) = f := primeField_sum ..
example (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    aeval (X ⊗ₜ[ZMod p] (1 : (ZMod p)[X]) + (1 : (ZMod p)[X]) ⊗ₜ[ZMod p] X) f =
      f ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] f ↔ ∀ n, f.coeff n ≠ 0 → ∃ i : ℕ, n = p ^ i :=
  tensor_iff p f
example (p : ℕ) [Fact p.Prime] (a : ℕ →₀ ZMod p) :
    Bialgebra.IsPrimitiveElem (ZMod p) (rankOne (ZMod p) (assemble p a)) :=
  (primeField p _).mpr ⟨a, rfl, fun _ h => assemble_injective p h⟩

example (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ →₀ K) :
    assemble p a = a.sum (fun i c => C c * X ^ (p ^ i)) := assemble_sum p a
example (p : ℕ) [Fact p.Prime] (v : Coalgebra.skewPrimitive (ZMod p)
    (1 : SymmetricAlgebra (ZMod p) (ZMod p)) 1) (i : ℕ) :
    (coordinateEquiv p (rankOne (ZMod p)) (rankOne_primitive _)).symm v i =
      ((rankOne (ZMod p)).symm v.val).coeff (p ^ i) := coordinateEquiv_read ..
example (p : ℕ) [Fact p.Prime] (g : (ZMod p)[X]) :
    (∀ s, (linearize p g).eval s = 0) ↔ X - 1 ∣ g := vanishes_iff p g

section
local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
example : (assemble 3 (Finsupp.single 20 (2 : ZMod 3))).coeff (3 ^ 20) = 2 := by
  rw [assemble_coeff, Finsupp.single_eq_same]
example : linearize 3 (X ^ 2 + C 2 : (ZMod 3)[X]) = X ^ 9 + C 2 * X := by
  rw [map_add, X_pow_eq_monomial, ← monomial_zero_left, linearize_monomial, linearize_monomial,
    monomial_one_right_eq_X_pow, pow_zero, monomial_zero_left, C_mul_X_eq_monomial,
    show 3 ^ 2 = 9 by decide]
example (x : ZMod 3) : (linearize 3 (X - 1 : (ZMod 3)[X])).eval x = 0 := by
  rw [prime_eval]; simp
example : linearize 3 (X - 1 : (ZMod 3)[X]) ≠ 0 := by
  rw [ne_eq, (linearize_injective 3).eq_iff' (map_zero _)]
  intro h; have hv := congrArg (eval (0 : ZMod 3)) (sub_eq_zero.mp h); simp at hv
example : (linearize 3 (X + 1 : (ZMod 3)[X])).comp (linearize 3 (X - 1)) =
    linearize 3 (X ^ 2 - 1) := by rw [← linearize_mul]; congr 1; ring
example : ¬ Bialgebra.IsPrimitiveElem (ZMod 3) (rankOne (ZMod 3) (1 : (ZMod 3)[X])) := by
  rw [map_one]; exact fun h => h.ne_one rfl
end

section
local instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
example : Bialgebra.IsPrimitiveElem (ZMod 2) ((rankOne (ZMod 2) X) ^ 128) :=
  (generatorPower_iff 2 _ (rankOne_primitive _) _).mpr ⟨7, by decide⟩
-- X³ + X² is the zero function on the two scalars but is not formally additive.
example (s : ZMod 2) : (X ^ 3 + X ^ 2 : (ZMod 2)[X]).eval s = 0 := by
  simp only [eval_add, eval_pow, eval_X]; fin_cases s <;> decide
example : ¬ Bialgebra.IsPrimitiveElem (ZMod 2) (rankOne (ZMod 2) (X ^ 3 + X ^ 2)) := by
  intro h
  have hs := (primitive_iff 2 _ (rankOne_primitive _) _).mp h 3
  have hc : ((X ^ 3 + X ^ 2 : (ZMod 2)[X]).coeff 3) ≠ 0 := by simp [coeff_X_pow]
  obtain ⟨i, hi⟩ := hs hc
  rcases i with _ | i
  · norm_num at hi
  · have e : 2 ∣ 3 := ⟨2 ^ i, hi.trans (pow_succ' ..)⟩; exact (by decide : ¬ 2 ∣ 3) e
end

end PrimitivePowerTests
