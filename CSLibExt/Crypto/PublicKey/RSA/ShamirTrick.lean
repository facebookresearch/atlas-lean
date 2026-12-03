/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA

/-!
# Shamir's trick: a common root from coprime exponents

Let `N > 0`, let `e` and `f` be coprime natural numbers, let `w` be a unit of `ZMod N`, and let
`y : ZMod N` satisfy `w ^ e = y ^ f`. Then there are `s : ℕ` and `t : ℤ` with `e * s - f * t = 1`,
and for every such pair the element `x = y ^ s * w ^ (-t)` satisfies `x ^ e = y`; if `y` is a unit,
so is `x` (`shamir_trick`). Only `w` is inverted, so `y` need not be a unit and `s` is a natural
number, while `t` may be negative: for `e = 0` and `f = 1` every such pair has `t = -1`.

The identity behind it, `(y ^ s * w ^ (-t)) ^ e = y`, holds in every commutative monoid for a unit
`w`, an element `y` with `w ^ e = y ^ f`, natural numbers `e`, `f` and `s`, and an integer `t` with
`e * s - f * t = 1` (`shamir_trick_pow_eq`). It needs neither `N > 0`, which `shamir_trick` keeps
from the source, nor the coprimality of `e` and `f`, which serves only to guarantee that such `s`
and `t` exist (`exists_mul_sub_mul_eq_one_of_coprime`).

For an RSA key (`Key`) with modulus `n`, public exponent `e` and private exponent `d`, let `w` be a
unit of `ZMod n`, let `y : ZMod n` satisfy `w ^ e = y ^ f` for a natural number `f`, and let `s : ℕ`
and `t : ℤ` satisfy `e * s - f * t = 1`. Then `y ^ s * w ^ (-t)` is the RSA decryption `y ^ d` of
`y` (`Key.shamir_trick_eq_decrypt`), since RSA decryption inverts encryption
(`Key.decrypt_encrypt`). So whoever knows such a `w` obtains `y ^ d` without the private exponent.

The source computes `s` and `t` with the extended Euclidean algorithm and states that the whole
computation is efficient; running time is not treated here.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 10.6.2, Theorem 10.6.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA

-- The identity behind Shamir's trick, in any commutative monoid: if `w` is a unit with
-- `w ^ e = y ^ f` and `e * s - f * t = 1` for natural `e`, `f`, `s` and an integer `t`, then
-- `(y ^ s * w ^ (-t)) ^ e = y`.
theorem shamir_trick_pow_eq {M : Type*} [CommMonoid M] {e f s : ℕ} {t : ℤ} {w : Mˣ} {y : M}
    (hwy : (w : M) ^ e = y ^ f) (hst : (e : ℤ) * s - f * t = 1) :
    (y ^ s * ((w ^ (-t) : Mˣ) : M)) ^ e = y := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg t
  · have h : e * s = f * n + 1 := by
      have : (e : ℤ) * s = f * n + 1 := by linear_combination hst
      exact_mod_cast this
    rw [zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_comm s e, h, pow_succ, pow_mul y f n,
      ← hwy, ← pow_mul (w : M) e n, mul_comm e n, pow_mul (w : M) n e,
      ← Units.val_pow_eq_pow_val w n, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  · have h : e * s + f * n = 1 := by
      have : (e : ℤ) * s + f * n = 1 := by linear_combination hst
      exact_mod_cast this
    rw [neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm n e, pow_mul (w : M) e n, hwy, ← pow_mul, ← pow_add, mul_comm s e, h, pow_one]

-- Coprime natural numbers `e` and `f` admit `s : ℕ` and `t : ℤ` with `e * s - f * t = 1`.
theorem exists_mul_sub_mul_eq_one_of_coprime {e f : ℕ} (hef : e.Coprime f) :
    ∃ (s : ℕ) (t : ℤ), (e : ℤ) * s - f * t = 1 := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · rw [Nat.coprime_zero_right] at hef
    exact ⟨1, 0, by simp [hef]⟩
  · obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hef
    have hf' : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
    refine ⟨(u % f).toNat, -v - e * (u / f), ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg u hf')]
    linear_combination huv + e * Int.emod_add_mul_ediv u f

/-- **Shamir's trick: a common root from coprime exponents.** Let $N > 0$, let $e$ and $f$ be
coprime natural numbers, let $w$ be a unit of $\mathbb{Z}/N\mathbb{Z}$, and let
$y \in \mathbb{Z}/N\mathbb{Z}$ satisfy $w^e = y^f$. Then there are $s \in \mathbb{N}$ and
$t \in \mathbb{Z}$ with $es - ft = 1$, and for all such $s$ and $t$ the element $x = y^s w^{-t}$ of
$\mathbb{Z}/N\mathbb{Z}$ satisfies $x^e = y$; if $y$ is a unit, so is $x$.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 10.6.2, Theorem 10.6. -/
theorem shamir_trick {N : ℕ} [NeZero N] {e f : ℕ} (hef : e.Coprime f) (w : (ZMod N)ˣ)
    (y : ZMod N) (hwy : (w : ZMod N) ^ e = y ^ f) :
    (∃ (s : ℕ) (t : ℤ), (e : ℤ) * s - f * t = 1) ∧
      ∀ (s : ℕ) (t : ℤ), (e : ℤ) * s - f * t = 1 →
        (y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N)) ^ e = y ∧
          (IsUnit y → IsUnit (y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N))) :=
  ⟨exists_mul_sub_mul_eq_one_of_coprime hef, fun _ _ hst =>
    ⟨shamir_trick_pow_eq hwy hst, fun hy => (hy.pow _).mul (Units.isUnit _)⟩⟩

-- For an RSA key with modulus `n`, public exponent `e` and private exponent `d`, a unit `w` of
-- `ZMod n` with `w ^ e = y ^ f` and a pair with `e * s - f * t = 1` give
-- `y ^ s * w ^ (-t) = y ^ d`: the root that Shamir's trick computes is the RSA decryption of `y`.
theorem Key.shamir_trick_eq_decrypt (key : Key) {f : ℕ} (w : (ZMod key.n)ˣ) (y : ZMod key.n)
    (hwy : (w : ZMod key.n) ^ key.e = y ^ f) {s : ℕ} {t : ℤ}
    (hst : (key.e : ℤ) * s - f * t = 1) :
    y ^ s * ((w ^ (-t) : (ZMod key.n)ˣ) : ZMod key.n) = key.decrypt y := by
  conv_rhs => rw [← shamir_trick_pow_eq hwy hst]
  exact (key.decrypt_encrypt _).symm

end Cslib.Crypto.PublicKey.RSA
