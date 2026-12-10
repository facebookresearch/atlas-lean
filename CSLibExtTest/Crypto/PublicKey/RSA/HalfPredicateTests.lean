/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.HalfPredicate
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the RSA half predicate

* For the odd modulus `N = 33` and `m = 6` (`33 ≤ 64`), decoding the half bits of every `x < 33`
  gives `x` back, by direct computation. For `x = 17` the bits are `1, 0, 0, 0, 0, 0`, so `c = 32`
  and `⌈32 · 33 / 64⌉ = 17`; for `x = 5` they are `0, 0, 1, 0, 0, 1`, so `c = 9 = ⌊64 · 5 / 33⌋`
  and `⌈9 · 33 / 64⌉ = 5`. The theorem gives the same.
* For the even modulus `N = 34`, `17` and `0` have the same half bits, and decoding the bits of
  `17` gives `0`.
* For the RSA key with primes `5` and `7` (modulus `35`) and exponents `e = d = 5`, an oracle that
  decrypts and compares with `35 / 2` lets the inverter recover the preimage `32` of `2` from six
  queries, and every preimage by the theorem; the adversaries built from it, and from an oracle for
  the least significant bit, win the RSA-inversion experiment with probability `1` when the key is
  drawn with probability `1`.
* The oddness of the modulus cannot be dropped from the RSA statements: for the key with primes `2`
  and `3` (modulus `6`) and exponents `e = d = 3`, the half-predicate oracle gives the same answers
  to the inverter's queries for the preimages `0` and `3`, and the inverter outputs `0` for both.
  For the even modulus `4`, the residue `3` exceeds `4 / 2` while `2 * 3 mod 4 = 2` is even.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.HalfPredicateTests

open Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.RSA Cslib.Crypto.Framework
  Cslib.Crypto.PublicKey.Assumptions

/-! ### The half bits determine `x` -/

/-- For `N = 33` and `m = 6`, decoding the half bits of every `x < 33` gives `x`. -/
example : ∀ x < 33, halfDecode 33 6 (fun k => halfBit 33 x (2 ^ k)) = x := by
  decide

/-- The half bits of `17` modulo `33` are `1, 0, 0, 0, 0, 0`; so `c = 32` and the decoding gives
`⌈32 · 33 / 64⌉ = 17`. -/
example : (List.range 6).map (fun k => halfBit 33 17 (2 ^ k)) =
      [true, false, false, false, false, false] ∧
    halfDigits 6 (fun k => halfBit 33 17 (2 ^ k)) = 32 ∧
    halfDecode 33 6 (fun k => halfBit 33 17 (2 ^ k)) = 17 := by
  decide

/-- The half bits of `5` modulo `33` are `0, 0, 1, 0, 0, 1`; so `c = 9 = ⌊64 · 5 / 33⌋` and the
decoding gives `⌈9 · 33 / 64⌉ = 5`. -/
example : (List.range 6).map (fun k => halfBit 33 5 (2 ^ k)) =
      [false, false, true, false, false, true] ∧
    halfDigits 6 (fun k => halfBit 33 5 (2 ^ k)) = 64 * 5 / 33 ∧
    halfDecode 33 6 (fun k => halfBit 33 5 (2 ^ k)) = 5 := by
  decide

/-- The theorem's first part for `N = 33`, `m = 6` and `x = 17`. -/
example : halfDecode 33 6 (fun k => halfBit 33 17 (2 ^ k)) = 17 :=
  (halfBit_oracle_inverts_rsa.1 (N := 33) (m := 6) (x := 17) ⟨16, rfl⟩ (by norm_num)
    (by norm_num)).1

/-! ### Oddness is necessary -/

/-- For the even modulus `34`, the theorem's second part: `17` and `0` have the same half bit at
every `r`. -/
example : ∀ r, halfBit 34 17 r = halfBit 34 0 r :=
  (halfBit_oracle_inverts_rsa.2.1 (N := 34) ⟨17, rfl⟩ (by norm_num)).2.2

/-- For the modulus `34` and `m = 6` (`34 ≤ 64`), the half bits of `17` are all `0`, those of `0`,
and decoding them gives `0`, not `17`. -/
example : (List.range 6).map (fun k => halfBit 34 17 (2 ^ k)) =
      (List.range 6).map (fun k => halfBit 34 0 (2 ^ k)) ∧
    halfDecode 34 6 (fun k => halfBit 34 17 (2 ^ k)) = 0 := by
  decide

/-! ### Inverting RSA -/

/-- The RSA key with primes `5` and `7` (modulus `35`) and `e = d = 5`, so that `e * d = 25 ≡ 1`
modulo `4` and modulo `6`. -/
def key35 : Key where
  p := 5
  q := 7
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 5
  d := 5
  hed_p := by decide
  hed_q := by decide

/-- The modulus `35` of `key35` is odd. -/
theorem odd_key35 : Odd key35.n := ⟨17, rfl⟩

/-- An oracle for the half predicate under `key35`: decrypt and compare with `35 / 2`. -/
def halfOracle35 (c : ZMod key35.n) : Bool := decide (key35.n < 2 * (key35.decrypt c).val)

/-- `halfOracle35` decides, for every RSA image `w ^ e`, whether `w > 35 / 2`. -/
theorem halfOracle35_encrypt (w : ZMod key35.n) :
    halfOracle35 (key35.encrypt w) = decide (key35.n < 2 * w.val) := by
  rw [halfOracle35, key35.decrypt_encrypt]

/-- With six queries, at `2 ^ (5 k) * 2` for `k < 6`, the inverter recovers the preimage `32` of
`2`: `32 ^ 5 = 2` in `ZMod 35`. -/
example : halfInvert key35.publicKey 6 halfOracle35 2 = 32 ∧ (32 : ZMod key35.n) ^ 5 = 2 := by
  decide

/-- The theorem's third part for `key35` and `m = 6`: the inverter recovers every preimage. -/
example (x : ZMod key35.n) : halfInvert key35.publicKey 6 halfOracle35 (key35.encrypt x) = x :=
  (halfBit_oracle_inverts_rsa.2.2.1 key35 halfOracle35 odd_key35 (by decide)
    halfOracle35_encrypt x).2

/-- The theorem's fourth part for `key35`: from the half-predicate oracle, one query at
`(2⁻¹) ^ 5 c` decides the least significant bit of the preimage of `c`. -/
example (w : ZMod key35.n) :
    halfOracle35 (2⁻¹ ^ key35.e * key35.encrypt w) = decide (w.val % 2 = 1) :=
  (halfBit_oracle_inverts_rsa.2.2.2.1 key35 halfOracle35 odd_key35).2 halfOracle35_encrypt w

/-- An oracle for every public key that decrypts with the exponent `5` of `key35` and outputs the
half predicate of the result. -/
def halfOracle (pk : PubKey) (c : ZMod pk.n) : Bool := decide (pk.n < 2 * (c ^ key35.d).val)

/-- An oracle for every public key that decrypts with the exponent `5` of `key35` and outputs the
least significant bit of the result. -/
def lsbOracle (pk : PubKey) (c : ZMod pk.n) : Bool := decide ((c ^ key35.d).val % 2 = 1)

/-- The only key of positive probability under `PMF.pure key35` is `key35`. -/
theorem eq_of_mem_support {key : Key} (h : key ∈ (PMF.pure key35).support) : key = key35 := by
  rwa [PMF.support_pure, Set.mem_singleton_iff] at h

/-- When `key35` is drawn with probability `1`, the adversary built from `halfOracle`, with coins in
`Unit`, wins the RSA-inversion experiment with probability `1`. -/
example : winProb (rsaGame (PMF.pure key35) (halfAdversary (S := Unit) halfOracle)) = 1 :=
  ((halfBit_oracle_inverts_rsa.2.2.2.2 (PMF.pure key35) halfOracle fun key h => by
      rw [eq_of_mem_support h]; exact odd_key35).1 fun key h w => by
    obtain rfl := eq_of_mem_support h
    change decide (key35.n < 2 * ((w ^ key35.e) ^ key35.d).val) = _
    rw [← pow_mul, key35.pow_ed])

/-- When `key35` is drawn with probability `1`, the adversary built from the oracle `lsbOracle` for
the least significant bit, with coins in `Bool`, wins the RSA-inversion experiment with
probability `1`. -/
example : winProb (rsaGame (PMF.pure key35) (lsbAdversary (S := Bool) lsbOracle)) = 1 :=
  ((halfBit_oracle_inverts_rsa.2.2.2.2 (PMF.pure key35) lsbOracle fun key h => by
      rw [eq_of_mem_support h]; exact odd_key35).2 fun key h w => by
    obtain rfl := eq_of_mem_support h
    change decide (((w ^ key35.e) ^ key35.d).val % 2 = 1) = _
    rw [← pow_mul, key35.pow_ed])

/-! ### An even modulus -/

/-- The RSA key with primes `2` and `3` (modulus `6`) and `e = d = 3`, so that `e * d = 9 ≡ 1`
modulo `1` and modulo `2`. -/
def key6 : Key where
  p := 2
  q := 3
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 3
  hed_p := by decide
  hed_q := by decide

/-- An oracle for the half predicate under `key6`: decrypt and compare with `6 / 2`. -/
def halfOracle6 (c : ZMod key6.n) : Bool := decide (key6.n < 2 * (key6.decrypt c).val)

/-- `halfOracle6` decides, for every RSA image `w ^ e`, whether `w > 6 / 2`. -/
example (w : ZMod key6.n) : halfOracle6 (key6.encrypt w) = decide (key6.n < 2 * w.val) := by
  rw [halfOracle6, key6.decrypt_encrypt]

/-- For the even modulus `6`, the oracle answers the inverter's queries `2 ^ (3 k) y`, `k < 3`
(`6 ≤ 2 ^ 3`), alike for the preimages `0` and `3`, and the inverter outputs `0` for both. -/
example : (∀ k < 3, halfOracle6 (2 ^ (k * key6.e) * key6.encrypt 0) =
      halfOracle6 (2 ^ (k * key6.e) * key6.encrypt 3)) ∧
    halfInvert key6.publicKey 3 halfOracle6 (key6.encrypt 0) = 0 ∧
    halfInvert key6.publicKey 3 halfOracle6 (key6.encrypt 3) = 0 := by
  decide

/-- For the even modulus `4`, the residue `3` exceeds `4 / 2`, but `2 * 3 = 2` in `ZMod 4` is
even. -/
example : 4 < 2 * (3 : ZMod 4).val ∧ (2 * 3 : ZMod 4).val % 2 = 0 := by
  decide

end Cslib.Crypto.PublicKey.RSA.HalfPredicateTests
