/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CBCMAC
public import Mathlib.Data.ZMod.Basic

/-!
# Length-prepended CBC-MAC

Blocks of `n` bits with bitwise XOR as addition, and the length-prepended CBC-MAC scheme, which
runs raw CBC-MAC (`cbcMacList`) on the message with its number of blocks prepended as one block.

## Main definitions

* `Cslib.Crypto.Modes.CBCMACBlock`: `n`-bit blocks, `Fin n → ZMod 2`.
* `Cslib.Crypto.Modes.lengthPrependedCbcMacScheme`: the MAC scheme, on messages of fewer than
  `2 ^ n` blocks.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Section 6.6.1 (Method 1: prepend length).
* M. Bellare, J. Kilian and P. Rogaway, *The Security of the Cipher Block Chaining Message
  Authentication Code*, Journal of Computer and System Sciences 61(3) (2000).
-/

@[expose] public section

namespace Cslib.Crypto.Modes

/-- An `n`-bit block, with pointwise addition modulo two representing bitwise XOR. -/
abbrev CBCMACBlock (n : ℕ) := Fin n → ZMod 2

/-- **CBC-MAC and its length-prepended variant.** For a keyed function `F` on `n`-bit blocks,
raw CBC-MAC is `cbcMacList (F k) m`: start at the zero block, update the accumulator by
`tⱼ = F k (tⱼ₋₁ + mⱼ)`, and return the final accumulator. Addition on `CBCMACBlock n` is XOR.
The length-prepended scheme applies this same raw construction to `encodeLength m.length :: m`,
encoding the original block count. A single `n`-bit length block requires a bounded domain;
here messages have fewer than `2 ^ n` blocks, and `encodeLength` is injective on that range.
Tags are deterministic, verification recomputes the tag, and key generation is `gen`.
The construction accepts any keyed function, including a PRF; no security bound is asserted.

Sources: M. Bellare, J. Kilian and P. Rogaway, *The Security of the Cipher Block Chaining
Message Authentication Code*, JCSS 61(3), 2000; D. Boneh and V. Shoup, *A Graduate Course
in Applied Cryptography*, version 0.6, 2023. -/
noncomputable def lengthPrependedCbcMacScheme (n : ℕ) (K : Type*) (gen : PMF K)
    (F : K → CBCMACBlock n → CBCMACBlock n)
    (encodeLength : Fin (2 ^ n) ↪ CBCMACBlock n) :
    {S : Cslib.Crypto.Framework.MACScheme
        {m : List (CBCMACBlock n) // m.length < 2 ^ n} K (CBCMACBlock n) //
      S.gen = gen ∧
      (∀ k m, S.tag k m = PMF.pure
        (cbcMacList (F k) (encodeLength ⟨m.val.length, m.property⟩ :: m.val))) ∧
      (∀ k m t, S.verify k m t = decide
        (cbcMacList (F k) (encodeLength ⟨m.val.length, m.property⟩ :: m.val) = t))} :=
  ⟨{ gen := gen
     tag := fun k m => PMF.pure
       (cbcMacList (F k) (encodeLength ⟨m.val.length, m.property⟩ :: m.val))
     verify := fun k m t => decide
       (cbcMacList (F k) (encodeLength ⟨m.val.length, m.property⟩ :: m.val) = t) },
    rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

end Cslib.Crypto.Modes
