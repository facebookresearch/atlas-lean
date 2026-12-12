/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.PNat.Defs

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sharkovsky order on the positive integers

`WantedExt.Dynamics.SharkovskyOrder.twoExp` is the exponent of `2` in a positive
integer. `WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT` places the positive
integers whose odd part exceeds `1` first, ordered lexicographically by exponent
of `2` and then odd part, before the pure powers of `2` (odd part `1`), which
come in descending order and end with `1`.

The private lemma `WantedExt.Dynamics.SharkovskyOrder.eq_of_coordinates`
reconstructs a positive integer from its exponent and odd part.

## Main results

* `WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT_isStrictLinearOrder` proves
  irreflexivity, transitivity, and trichotomy. Its proof uses positivity of the
  odd parts and reconstruction from the exponent and odd part.

## References

* A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself",
  _Ukrainskiĭ Mat. Zh._ 16 (1964), no. 1, 61–71; English translation in
  _International Journal of Bifurcation and Chaos_ 5 (1995), 1263–1273,
  https://doi.org/10.1142/S0218127495000934.
* K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof",
  _American Mathematical Monthly_ 118 (2011), no. 3, 229–244, Section 1,
  https://doi.org/10.4169/amer.math.monthly.118.03.229.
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

private theorem eq_of_coordinates (m n : ℕ+) (ha : twoExp m = twoExp n)
    (hu : ordCompl[2] (m : ℕ) = ordCompl[2] (n : ℕ)) : m = n := by
  apply Subtype.ext
  calc
    (m : ℕ) = 2 ^ twoExp m * ordCompl[2] (m : ℕ) :=
      (Nat.ordProj_mul_ordCompl_eq_self (m : ℕ) 2).symm
    _ = 2 ^ twoExp n * ordCompl[2] (n : ℕ) := by rw [ha, hu]
    _ = (n : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) 2

/-- **The Sharkovsky order is a strict linear order on the positive integers.**
The relation is irreflexive, transitive, and trichotomous.

Source: A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the
line into itself", _Ukrainskiĭ Mat. Zh._ 16 (1964), no. 1, 61–71; English
translation in _International Journal of Bifurcation and Chaos_ 5 (1995),
1263–1273, https://doi.org/10.1142/S0218127495000934.

Source: K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", _American
Mathematical Monthly_ 118 (2011), no. 3, 229–244, Section 1,
https://doi.org/10.4169/amer.math.monthly.118.03.229. -/
public theorem sharkovskyGT_isStrictLinearOrder :
    (∀ m : ℕ+, ¬sharkovskyGT m m) ∧
      (∀ m n k : ℕ+, sharkovskyGT m n → sharkovskyGT n k → sharkovskyGT m k) ∧
      ∀ m n : ℕ+, sharkovskyGT m n ∨ m = n ∨ sharkovskyGT n m
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    dsimp [sharkovskyGT]
    omega
  · intro m n k hmn hnk
    dsimp [sharkovskyGT] at hmn hnk ⊢
    omega
  · intro m n
    by_cases h : m = n
    · exact Or.inr (Or.inl h)
    · have hm := Nat.ordCompl_pos 2 m.property.ne'
      have hn := Nat.ordCompl_pos 2 n.property.ne'
      have hcoords : ¬(twoExp m = twoExp n ∧
          ordCompl[2] (m : ℕ) = ordCompl[2] (n : ℕ)) :=
        fun h' => h (eq_of_coordinates m n h'.1 h'.2)
      dsimp [sharkovskyGT, PNat.val] at hm hn hcoords ⊢
      omega

end WantedExt.Dynamics.SharkovskyOrder
