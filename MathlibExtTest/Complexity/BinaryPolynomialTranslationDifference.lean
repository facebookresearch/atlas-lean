/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryPolynomialTranslationDifference

open BinaryPolynomial Finset
open scoped BigOperators

-- The difference of two translates of a constant polynomial is the zero function.
example {n : ℕ} (a : Finset (Fin n) → ZMod 2) (degree : ∀ S : Finset (Fin n), 0 < S.card → a S = 0)
    (x y z : Fin n → ZMod 2) :
    (∑ S, a S * ∏ i ∈ S, (x i + y i)) = ∑ S, a S * ∏ i ∈ S, (x i + z i) := by
  obtain ⟨b,hb,e⟩ := translation_difference_degree (d := 0) a degree y z
  apply sub_eq_zero.mp; rw [e]; simp [hb _ (Nat.zero_le _)]
