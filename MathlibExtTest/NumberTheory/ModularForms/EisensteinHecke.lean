/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinHecke

open MetaMathlibExt MetaMathlibExt.EisensteinHecke

-- The Eisenstein coefficients satisfy the Hecke recurrence.
#check @EisensteinHecke.isHeckeRec_eisCoeff

-- With trivial characters modulo `1` and `k = 2`, the twisted divisor sum is `σ₁`: `σ₁(2) = 3`.
example : eisCoeff 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 2 = 3 := by
  have h1 : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := fun x ↦ by
    rw [Subsingleton.elim x 1, map_one]
  rw [eisCoeff, Nat.prime_two.divisors, Finset.sum_pair (by norm_num)]
  simp only [h1]
  norm_num
