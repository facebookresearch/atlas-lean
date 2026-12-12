/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EisensteinNormRepresentations

open MetaMathlibExt

example : ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = 13 :=
  (prime_eisenstein_norm_rep_iff 13 (by decide)).mpr (Or.inr rfl)

example : ¬ ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = 2 := by
  intro h
  have he := (prime_eisenstein_norm_rep_iff 2 (by decide)).mp h
  exact (by decide : ¬ ((2 : ℕ) = 3 ∨ 2 % 3 = 1)) he

-- The ramified prime and a split odd prime for the diagonal form.
example : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = 3 :=
  (prime_sq_add_three_mul_sq_rep_iff 3 (by decide)).mpr (Or.inl rfl)
example : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = 7 :=
  (prime_sq_add_three_mul_sq_rep_iff 7 (by decide)).mpr (Or.inr rfl)
