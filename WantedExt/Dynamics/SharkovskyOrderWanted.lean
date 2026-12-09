/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.PNat.Defs

/-!
# Sharkovsky order on the positive integers

The Sharkovsky order `≻_S` is the strict linear order on `ℕ+` in which the odd
integers greater than `1` come first, followed by `2`, `4`, … times the odd
integers greater than `1`, and ending with the pure powers of `2` in descending
order (`… ≻ 8 ≻ 4 ≻ 2 ≻ 1`).
-/

@[expose] public section

namespace WantedExt.Dynamics.SharkovskyOrder

/-- **Exponent of `2` in a positive integer.** The exponent of `2` in the prime factorization
of `m` (the 2-adic valuation). -/
def twoExp (m : ℕ+) : ℕ :=
  Nat.factorization (m : ℕ) 2

/-- The Sharkovsky order `≻_S` on the positive integers: `sharkovskyGT m n` means
`m ≻_S n`, i.e. `m` precedes `n`. Writing `m = 2^a * u` and `n = 2^b * v` with
`u` and `v` odd, `m ≻_S n` holds when both odd parts exceed `1` and `(a, u)`
precedes `(b, v)` lexicographically (the odd integers greater than `1` first,
then `2`, `4`, … times them); when `u > 1 = v` (the odd-part block precedes the
pure powers of `2`); or when `u = v = 1` and `b < a` (the pure powers of `2` in
descending order, ending with `1`).

Source: A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the
line into itself", _Ukrainskiĭ Mat. Zh._ 16 (1964), no. 1, 61–71; English
translation in _International Journal of Bifurcation and Chaos_ 5 (1995),
1263–1273, https://doi.org/10.1142/S0218127495000934.

Source: K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", _American
Mathematical Monthly_ 118 (2011), no. 3, 229–244, Section 1,
https://doi.org/10.4169/amer.math.monthly.118.03.229. -/
def sharkovskyGT (m n : ℕ+) : Prop :=
  let a := twoExp m
  let u := ordCompl[2] (m : ℕ)
  let b := twoExp n
  let v := ordCompl[2] (n : ℕ)
  (1 < u ∧ 1 < v ∧ (a < b ∨ (a = b ∧ u < v))) ∨
    (1 < u ∧ v = 1) ∨
    (u = 1 ∧ v = 1 ∧ b < a)

/-- **The Sharkovsky order is a strict linear order on the positive integers.**
The relation is irreflexive, transitive, and trichotomous.

Source: A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the
line into itself", _Ukrainskiĭ Mat. Zh._ 16 (1964), no. 1, 61–71; English
translation in _International Journal of Bifurcation and Chaos_ 5 (1995),
1263–1273, https://doi.org/10.1142/S0218127495000934.

Source: K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", _American
Mathematical Monthly_ 118 (2011), no. 3, 229–244, Section 1,
https://doi.org/10.4169/amer.math.monthly.118.03.229. -/
theorem_wanted sharkovskyGT_isStrictLinearOrder :
    (∀ m : ℕ+, ¬sharkovskyGT m m) ∧
      (∀ m n k : ℕ+, sharkovskyGT m n → sharkovskyGT n k → sharkovskyGT m k) ∧
      ∀ m n : ℕ+, sharkovskyGT m n ∨ m = n ∨ sharkovskyGT n m

end WantedExt.Dynamics.SharkovskyOrder
