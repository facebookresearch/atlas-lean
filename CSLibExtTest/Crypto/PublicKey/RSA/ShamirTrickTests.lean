/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.ShamirTrick
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Shamir's trick

* The source's warm-up example `e = 3`, `f = 2`, where `x = y / w`, in `ZMod 15`: the unit
  `w = 4` and `y = 8` satisfy `w ^ 3 = y ^ 2`, the pair `s = t = 1` gives `x = 8 * 4⁻¹ = 2`, and
  `2 ^ 3 = 8`, as direct computation confirms.
* Exponents `e = 5`, `f = 3` in `ZMod 35`: the unit `w = 8` and `y = 32` satisfy
  `w ^ 5 = y ^ 3`, and the pair `s = 2`, `t = 3` gives `x = 32 ^ 2 * 8 ^ (-3) = 2`, with
  `2 ^ 5 = 32`.
* `t` must be allowed to be negative: for `e = 0` and `f = 1`, no natural numbers `s` and `t`
  satisfy `e * s - f * t = 1`, while `s = 0`, `t = -1` does, and the theorem applies with it.
* `y` need not be a unit: for `e = 1`, `f = 0` and `w = 1`, the non-unit `y = 3` of `ZMod 15`
  meets the hypotheses, and `x = y`.
* The coprimality of `e` and `f` cannot be dropped: in `ZMod 15`, `w = 1` and `y = 14` satisfy
  `w ^ 2 = y ^ 2`, but `14` has no square root.
* For the RSA key with primes `3, 11` and exponents `e = 3`, `d = 7`, the unit `w = 4` and `y = 8`
  of `ZMod 33` satisfy `w ^ 3 = y ^ 2`, and the root `x = 2` that Shamir's trick computes is the
  RSA decryption `8 ^ 7` of `8`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.ShamirTrickTests

open Cslib.Crypto.PublicKey

/-- The unit `4` of `ZMod 15`, its own inverse since `4 * 4 = 16 = 15 + 1`. -/
def w15 : (ZMod 15)ˣ := ⟨4, 4, by decide, by decide⟩

/-- The unit `8` of `ZMod 35`, with inverse `22` since `8 * 22 = 176 = 5 * 35 + 1`. -/
def w35 : (ZMod 35)ˣ := ⟨8, 22, by decide, by decide⟩

/-- The source's example `e = 3`, `f = 2`: from `4 ^ 3 = 8 ^ 2` in `ZMod 15` and
`3 * 1 - 2 * 1 = 1`, `x = 8 * 4⁻¹` is a cube root of `8`, and it is a unit if `8` is one. -/
example : ((8 : ZMod 15) ^ 1 * ((w15 ^ (-1 : ℤ) : (ZMod 15)ˣ) : ZMod 15)) ^ 3 = 8 ∧
    (IsUnit (8 : ZMod 15) →
      IsUnit ((8 : ZMod 15) ^ 1 * ((w15 ^ (-1 : ℤ) : (ZMod 15)ˣ) : ZMod 15))) :=
  (RSA.shamir_trick (e := 3) (f := 2) (by norm_num) w15 8 (by decide)).2 1 1 (by norm_num)

/-- Direct computation agrees: `x = 8 * 4 = 2` in `ZMod 15`, and `2 ^ 3 = 8`. -/
example : (8 : ZMod 15) ^ 1 * ((w15 ^ (-1 : ℤ) : (ZMod 15)ˣ) : ZMod 15) = 2 ∧
    (2 : ZMod 15) ^ 3 = 8 := by
  decide

/-- Exponents `e = 5`, `f = 3`: from `8 ^ 5 = 32 ^ 3` in `ZMod 35` and `5 * 2 - 3 * 3 = 1`,
`x = 32 ^ 2 * 8 ^ (-3)` is a fifth root of `32`. -/
example : ((32 : ZMod 35) ^ 2 * ((w35 ^ (-3 : ℤ) : (ZMod 35)ˣ) : ZMod 35)) ^ 5 = 32 :=
  ((RSA.shamir_trick (e := 5) (f := 3) (by norm_num) w35 32 (by decide)).2 2 3 (by norm_num)).1

/-- Direct computation agrees: `x = 2` in `ZMod 35`, and `2 ^ 5 = 32`. -/
example : (32 : ZMod 35) ^ 2 * ((w35 ^ (-3 : ℤ) : (ZMod 35)ˣ) : ZMod 35) = 2 ∧
    (2 : ZMod 35) ^ 5 = 32 := by
  decide

/-- For `e = 0` and `f = 1`, no natural numbers `s` and `t` satisfy `e * s - f * t = 1`. -/
example : ∀ s t : ℕ, (0 : ℤ) * s - 1 * t ≠ 1 := by
  intro s t
  omega

/-- For `e = 0` and `f = 1`, the pair `s = 0`, `t = -1` works: `w ^ 0 = 1 = 1 ^ 1`, and
`x = 1 ^ 0 * w ^ 1` satisfies `x ^ 0 = 1`. -/
example : ((1 : ZMod 15) ^ 0 * ((w15 ^ (-(-1) : ℤ) : (ZMod 15)ˣ) : ZMod 15)) ^ 0 = 1 :=
  ((RSA.shamir_trick (e := 0) (f := 1) (by norm_num) w15 1 (by simp)).2 0 (-1)
    (by norm_num)).1

/-- `y` need not be a unit: with `e = 1`, `f = 0` and `w = 1`, the non-unit `3` of `ZMod 15`
satisfies `1 ^ 1 = 3 ^ 0`, and with `s = 1`, `t = 7` the theorem gives `x ^ 1 = 3` for
`x = 3 * 1 ^ (-7) = 3`. -/
example : ¬ IsUnit (3 : ZMod 15) ∧
    ((3 : ZMod 15) ^ 1 * (((1 : (ZMod 15)ˣ) ^ (-7 : ℤ) : (ZMod 15)ˣ) : ZMod 15)) ^ 1 = 3 := by
  refine ⟨?_, ((RSA.shamir_trick (e := 1) (f := 0) (by norm_num) 1 3 (by simp)).2 1 7
    (by norm_num)).1⟩
  have h3 : ((3 : ℕ) : ZMod 15) = 3 := by norm_num
  rw [← h3, ZMod.isUnit_iff_coprime]
  decide

/-- The coprimality of `e` and `f` cannot be dropped: `1 ^ 2 = 14 ^ 2` in `ZMod 15`, but `14` is
no square in `ZMod 15`. -/
example : (1 : ZMod 15) ^ 2 = 14 ^ 2 ∧ ∀ x : ZMod 15, x ^ 2 ≠ 14 := by
  decide

/-- The RSA key with primes `3` and `11` (modulus `33`), `e = 3` and `d = 7`, so that
`e * d = 21 ≡ 1` modulo `2` and modulo `10`. -/
def key311 : RSA.Key where
  p := 3
  q := 11
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 7
  hed_p := by decide
  hed_q := by decide

/-- The unit `4` of `ZMod 33`, with inverse `25` since `4 * 25 = 100 = 3 * 33 + 1`. -/
def w33 : (ZMod key311.n)ˣ := ⟨4, 25, by decide, by decide⟩

/-- For the key `key311`, from `4 ^ 3 = 8 ^ 2` in `ZMod 33` and `3 * 1 - 2 * 1 = 1`, the root
`x = 8 * 4⁻¹` that Shamir's trick computes is the RSA decryption of `8`. -/
example : (8 : ZMod key311.n) ^ 1 * ((w33 ^ (-1 : ℤ) : (ZMod key311.n)ˣ) : ZMod key311.n) =
    key311.decrypt 8 :=
  key311.shamir_trick_eq_decrypt (f := 2) w33 8 (by decide) (by norm_num [key311])

/-- Direct computation agrees: both sides are `2`, as `8 * 25 = 200 = 6 * 33 + 2` and
`8 ^ 7 = 2 ^ 21 ≡ 2` modulo `33`. -/
example : (8 : ZMod key311.n) ^ 1 * ((w33 ^ (-1 : ℤ) : (ZMod key311.n)ˣ) : ZMod key311.n) = 2 ∧
    key311.decrypt 8 = 2 := by
  decide

end Cslib.Crypto.PublicKey.RSA.ShamirTrickTests
