/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Powers `a ^ (k * (q - 1) + 1) = a` in finite fields and their products

In a finite field with `q` elements every element satisfies `x ^ (m * (q - 1) + 1) = x`. For a ring
`R ≅ K × L` with `K`, `L` finite fields of orders `q₁`, `q₂`, it follows that
`a ^ (k * ((q₁ - 1) * (q₂ - 1)) + 1) = a` for every `a : R`; for `R = ZMod (p * q)` with distinct
primes `p`, `q` this is the correctness identity behind RSA decryption.

## Main results

* `FiniteField.pow_mul_card_sub_one_add_one`: the identity in a finite field.
* `FiniteField.pow_mul_card_sub_one_mul_card_sub_one_add_one`: the identity in a ring isomorphic to
  a product of two finite fields.
-/

@[expose] public section

namespace FiniteField

/-- In a finite field `F`, `x ^ (m * (#F - 1) + 1) = x` for every `x` and every `m`. -/
theorem pow_mul_card_sub_one_add_one {F : Type*} [Field F] [Fintype F] (x : F) (m : ℕ) :
    x ^ (m * (Fintype.card F - 1) + 1) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxpow : x ^ (Fintype.card F - 1) = 1 := by
      apply FiniteField.pow_card_sub_one_eq_one
      exact hx
    calc
      x ^ (m * (Fintype.card F - 1) + 1) =
          x ^ ((Fintype.card F - 1) * m + 1) := by
            rw [Nat.mul_comm m (Fintype.card F - 1)]
      _ = (x ^ (Fintype.card F - 1)) ^ m * x := by
            rw [pow_add, pow_mul, pow_one]
      _ = x := by
            simp [hxpow]

/-- If a commutative ring `R` is isomorphic to a product `K × L` of finite fields, then
`a ^ (k * ((#K - 1) * (#L - 1)) + 1) = a` for every `a : R` and every `k`. -/
theorem pow_mul_card_sub_one_mul_card_sub_one_add_one {R K L : Type*} [CommRing R] [Field K]
    [Field L] [Fintype K] [Fintype L] (e : R ≃+* K × L) (a : R) (k : ℕ) :
    a ^ (k * ((Fintype.card K - 1) * (Fintype.card L - 1)) + 1) = a := by
  apply e.injective
  simp only [map_pow]
  apply Prod.ext
  · change
      (e a).1 ^
          (k * ((Fintype.card K - 1) * (Fintype.card L - 1)) + 1) =
        (e a).1
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      (pow_mul_card_sub_one_add_one (e a).1 (k * (Fintype.card L - 1)))
  · change
      (e a).2 ^
          (k * ((Fintype.card K - 1) * (Fintype.card L - 1)) + 1) =
        (e a).2
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      (pow_mul_card_sub_one_add_one (e a).2 (k * (Fintype.card K - 1)))

end FiniteField
