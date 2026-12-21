/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.LamportBitstring

/-!
# Tests for Lamport's scheme on bitstrings

* Blocks of a bitstring, with missing bits false, and the secret key they form at `n = 2`.
* With the bit-reversal family `f n x = (x 0, …, x (n - 1))` reversed, at security parameter
  `2` and with secret-key coins `10 00 11 01`: the honest signature on the message `(1, 0)`
  is `00 11` and verifies; it does not verify for the messages `(0, 0)` or `(1, 1)`, and a
  signature with one flipped bit does not verify for `(1, 0)`.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.LamportBitstringTests

open Cslib.Crypto.Signatures.Lamport

/-- Bits `2` and `3` of a four-bit string. -/
example : List.ofFn (block 2 1 [true, false, false, true]) = [false, true] := by decide

/-- A block past the end of the string is all false. -/
example : List.ofFn (block 2 3 [true, true, true]) = [false, false] := by decide

/-- The secret-key coins `10 00 11 01`. -/
def coins : List Bool := [true, false, false, false, true, true, false, true]

/-- The secret key of `coins` at `n = 2`: `sk (0, 0) = 10`, `sk (0, 1) = 00`, `sk (1, 0) = 11`
and `sk (1, 1) = 01`. -/
example : (List.ofFn fun i : Fin 2 => (List.ofFn (bitKey 2 coins (i, false)),
    List.ofFn (bitKey 2 coins (i, true)))) =
      [([true, false], [false, false]), ([true, true], [false, true])] := by decide

/-- The bit-reversal family. -/
def rev (n : ℕ) (x : Fin n → Bool) : List Bool := (List.ofFn x).reverse

/-- The public key of `coins` at security parameter `2`. -/
def pk : List Bool := (bitGen rev ([true, true], coins)).1

/-- The secret key is the coin string. -/
example : (bitGen rev ([true, true], coins)).2 = coins := rfl

/-- The honest signature on `(1, 0)` reveals `sk (0, 1) = 00` and `sk (1, 0) = 11`. -/
example : bitSign ([true, true], coins, [true, false], []) = [false, false, true, true] := by
  decide

/-- The honest signature on `(1, 0)` verifies. -/
example : bitVerify rev ([true, true], pk, [true, false], [false, false, true, true]) = true := by
  decide

/-- The signature on `(1, 0)` does not verify for `(0, 0)`. -/
example : bitVerify rev ([true, true], pk, [false, false], [false, false, true, true]) = false :=
  by decide

/-- The signature on `(1, 0)` does not verify for `(1, 1)`. -/
example : bitVerify rev ([true, true], pk, [true, true], [false, false, true, true]) = false :=
  by decide

/-- A signature with its last bit flipped does not verify for `(1, 0)`. -/
example : bitVerify rev ([true, true], pk, [true, false], [false, false, true, false]) = false :=
  by decide

end Cslib.Crypto.Signatures.LamportBitstringTests
