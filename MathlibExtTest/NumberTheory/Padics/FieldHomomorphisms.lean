/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.FieldHomomorphisms

-- A ring endomorphism of `ℚ_[5]` fixes every element.
example [Fact (Nat.Prime 5)] (f : ℚ_[5] →+* ℚ_[5]) (x : ℚ_[5]) : f x = x := by
  rw [Padic.ringHom_eq_id f]
  rfl

-- `ℚ_[2]` and `ℚ_[3]` are not isomorphic fields.
example [Fact (Nat.Prime 2)] [Fact (Nat.Prime 3)] : IsEmpty (ℚ_[2] ≃+* ℚ_[3]) :=
  Padic.isEmpty_ringEquiv (by norm_num)

-- In `ℤ_[3]`, the element `7 ≡ 1 [mod 3]` is a square.
example [Fact (Nat.Prime 3)] : ∃ w : ℤ_[3], w ^ 2 = 7 :=
  PadicInt.exists_pow_eq_of_dvd_sub_one ⟨2, by norm_num⟩ (by norm_num)
