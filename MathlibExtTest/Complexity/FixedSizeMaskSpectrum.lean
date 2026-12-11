/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedSizeMaskSpectrum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) :
    let h := fun (T : Finset (Fin n)) x => ∑ S : Finset (Fin n),
      (if S ⊆ T then boolFourierCoeff n f S else 0) * cubeChi n S x
    (𝔼 T ∈ (univ : Finset (Fin n)).powersetCard n, 𝔼 x, (f x - h T x)^2) = 0 := by
  have b := (fixed_size_mask_spectrum n (le_refl n) f).2
  simpa only [show ∀ S : Finset (Fin n), S.card ≤ n from fun S => by simpa using S.card_le_univ,
    ite_true, Nat.choose_self, Nat.cast_one, div_one, sub_self, zero_mul, sum_const_zero] using b
