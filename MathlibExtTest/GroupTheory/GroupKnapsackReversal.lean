/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupKnapsackReversal
import Mathlib.Algebra.Group.Basic

open GroupKnapsack

variable {G : Type*} [Group G]

private def bases (a b : G) : Fin 2 → G := fun i => if i = 0 then a else b

-- Unequal exponents move with their bases, and the second inverse factor goes first.
example (a b : G) :
    (List.ofFn fun i => reverseInverseBases (bases a b) i ^
      (if i.rev = 0 then 1 else 2 : ℕ)).prod = (b ^ (2 : ℕ))⁻¹ * a⁻¹ := by
  calc
    _ = (List.ofFn fun i => bases a b i ^ (if i = 0 then 1 else 2 : ℕ)).prod⁻¹ :=
      prod_pow_reverseInverseBases (bases a b) (fun i => if i = 0 then 1 else 2)
    _ = (b ^ (2 : ℕ))⁻¹ * a⁻¹ := by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp [bases, mul_inv_rev]

-- A negative exponent on the first position is still negative on its reversed position.
example (a b : G) : IntSolvable (reverseInverseBases (bases a b)) (a⁻¹ * b ^ (2 : ℤ))⁻¹ := by
  apply (intSolvable_reverseInverse_iff (bases a b) (a⁻¹ * b ^ (2 : ℤ))).mpr
  refine ⟨fun i => if i = 0 then -1 else 2, ?_⟩
  rw [List.ofFn_succ, List.ofFn_succ]
  simp [bases]

-- Both factors use the same variable. On reversal the exponent is reused, not reindexed.
example (a b : G) (x : Unit → ℕ) :
    ((reverseInverseEquation [ExponentFactor.pow a (), ExponentFactor.pow b ()]).map
      (ExponentFactor.eval x)).prod = (a ^ x () * b ^ x ())⁻¹ := by
  rw [prod_eval_reverseInverseEquation]
  simp [ExponentFactor.eval]

example (a : G) (x : Unit → ℕ) :
    (∀ e ∈ ([[], [ExponentFactor.const a]].map reverseInverseEquation),
      (e.map (ExponentFactor.eval x)).prod = 1) ↔ a = 1 := by
  rw [satisfies_reverseInverseEquations_iff]
  simp [ExponentFactor.eval]
