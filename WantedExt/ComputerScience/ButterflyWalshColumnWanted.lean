/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.PilingUp
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace Cslib.Crypto.SymmetricKey.PilingUp

/-- Natural-index bits, with coordinate `k` having weight `2 ^ k`. -/
def walshIndexBits (n : ℕ) (i : Fin (2 ^ n)) : Fin n → Bool :=
  fun k => i.val.testBit k.val

/-- **Butterfly algorithm for one component Walsh column.** For positive input and output
widths, a complete lookup table `s` and any output mask `v`, including zero, return a signed
integer array of length `2 ^ n`. Fixed-length arrays are represented by `Fin (2 ^ n) → ℤ`.
Input and output indices both use `walshIndexBits`.

Initialize `A₀[i] = (-1)^(v · s(i))`. At stage `k < n`, put `h = 2 ^ k`; for every block start
`b` divisible by `2 * h` with `b + 2 * h ≤ 2 ^ n`, and every offset `j < h`, read both entries
from stage `k` and write their sum at `b + j` and their difference at `b + j + h` in stage
`k + 1`. Return stage `n` in natural index order. All operations use exact integers, with no
division, absolute value, bit reversal, or modular reduction. For the one-bit identity lookup
and mask `1`, the initial pair `(1, -1)` becomes `(0, 2)`.

Source: Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, §2.3,
algorithm “Fast Fourier-Hadamard transform” and Figure 2.1, applied to a component sign:
https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf. -/
def_wanted butterflyWalshColumn (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : (Fin n → Bool) → (Fin m → Bool)) (v : Fin m → Bool) :
    { out : Fin (2 ^ n) → ℤ //
      ∃ A : Fin (n + 1) → Fin (2 ^ n) → ℤ,
        (∀ i, A 0 i = (-1 : ℤ) ^ (parity v (s (walshIndexBits n i))).toNat) ∧
        (∀ (k : Fin n) (b j : ℕ) (p q : Fin (2 ^ n)),
          2 * 2 ^ k.val ∣ b → b + 2 * 2 ^ k.val ≤ 2 ^ n → j < 2 ^ k.val →
          p.val = b + j → q.val = b + j + 2 ^ k.val →
          A k.succ p = A k.castSucc p + A k.castSucc q ∧
          A k.succ q = A k.castSucc p - A k.castSucc q) ∧
        out = A (Fin.last n) }

end Cslib.Crypto.SymmetricKey.PilingUp

end
