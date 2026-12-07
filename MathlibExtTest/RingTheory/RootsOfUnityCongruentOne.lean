/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.RootsOfUnityCongruentOne
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tests for roots of unity congruent to one modulo a power of a prime

In `ℤ_[ℓ]`, `1 + ℓ ^ m ℤ_ℓ` has no nontrivial roots of unity when `ℓ ^ m ≥ 3`.
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.RootsOfUnityCongruentOne

/-- In `ℤ_[ℓ]`, a root of unity congruent to `1` modulo `ℓ ^ m`, with `ℓ ^ m ≥ 3`, is `1`. -/
example (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (m n : ℕ) (hm : 3 ≤ ℓ ^ m) (hn : n ≠ 0) (ζ : ℤ_[ℓ])
    (hζ : ζ ^ n = 1) (hc : (ℓ : ℤ_[ℓ]) ^ m ∣ ζ - 1) : ζ = 1 := by
  refine eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one hℓ.out
    (mul_right_injective₀ (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) (fun x hx => ?_) hm hc hn hζ
  refine IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[ℓ]) x fun s => ?_
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top,
    SModEq.zero, Ideal.mem_span_singleton]
  exact hx s

/-- In `ℤ_[3]`, an element of finite order congruent to `1` modulo `3` is `1`. -/
example (n : ℕ) (hn : n ≠ 0) (ζ : ℤ_[3]) (hζ : ζ ^ n = 1) (hc : (3 : ℤ_[3]) ∣ ζ - 1) :
    ζ = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one (ℓ := 3) (m := 1) Nat.prime_three
    (mul_right_injective₀ (by norm_num)) (fun x hx => ?_) (by norm_num) (by simpa using hc) hn hζ
  refine IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[3]) x fun s => ?_
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top,
    SModEq.zero, Ideal.mem_span_singleton]
  exact hx s

end MathlibExtTest.RingTheory.RootsOfUnityCongruentOne
