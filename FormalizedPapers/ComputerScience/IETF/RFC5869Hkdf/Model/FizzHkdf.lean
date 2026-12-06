/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `fizz/crypto/Hmac.cpp` and `fizz/crypto/Hkdf.cpp` from Fizz (https://github.com/facebookincubator/fizz), commit `b5e2f12e37a62dd7982c00b921bf69753aafa1bb`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hkdf

/-!
# Fizz HMAC and HKDF (model)

Transcribed from Fizz's `crypto/Hmac.cpp` and `crypto/Hkdf.cpp`; The credit block above names the revision. A `Status` error becomes `Failure.error`. A failed `FIZZ_CHECK*`
aborts the process and becomes `Failure.check`. Writing past a fixed-size `std::array` is
undefined behavior and becomes `Failure.undefined`. A thrown C++ exception becomes
`Failure.exception`. The streaming `Hasher` (`hash_update`
then `hash_final`) is modeled as `H` of the concatenated updates, and every hasher operation
(`make`, `hash_update`, `hash_final`) is assumed to succeed: their `Status` failure branches
(`Hmac.cpp:27-29`, `:47-51`, `:63-82`) are not modeled, so the model is the trace of a call
whose hasher does not fail.
-/

namespace Hkdf.Model.Fizz

/-- How a Fizz call fails. -/
inductive Failure where
  | error (msg : String)
  | check (msg : String)
  | undefined (msg : String)
  | exception (msg : String)
  deriving DecidableEq, Repr

/-- The result of a Fizz call. -/
abbrev Outcome := Except Failure

/-- `kHashMaxBlockSize` (`crypto/Crypto.h`): the size of `hmac`'s `std::array` buffers. -/
def kHashMaxBlockSize : Nat := 128

/-- `memcpy(dst, src, src.size())` into the front of `dst`. -/
def overwrite (dst src : Bytes) : Bytes := src ++ dst.drop src.length

/-- `hmac` (`Hmac.cpp`): `finalKey` is zero-filled to `B`, then receives `H(key)` (an `L`-octet
`hash_final`) or `key`; the pads are `memset` and XORed with `finalKey`. -/
def hmac (h : HashFn) (key input : Bytes) : Outcome Bytes :=
  let L := h.L
  let B := h.B
  if B = 0 then .error (.check "B > 0")
  else if kHashMaxBlockSize < B then .error (.undefined "memset past std::array<uint8_t, 128>")
  else
    let finalKey :=
      if B < key.length then overwrite (zeros B) ((h.H key).take L) else overwrite (zeros B) key
    let innerPad := List.zipWith (· ^^^ ·) (List.replicate B 0x36) finalKey
    let outerPad := List.zipWith (· ^^^ ·) (List.replicate B 0x5c) finalKey
    let innerDigest := (h.H (innerPad ++ input)).take L
    .ok (h.H (outerPad ++ innerDigest))

/-- `Hkdf::extract`: `salt.empty() ? zeros(hlen) : salt`, then `hmac`. -/
def extract (h : HashFn) (salt ikm : Bytes) : Outcome Bytes :=
  let salt' := if salt.isEmpty then zeros h.L else salt
  hmac h salt' ikm

/-- Rounds `round, round+1, ...` of `Hkdf::expand`: `memcpy` of `T(round-1)`, then
`*roundNum = round` (a `size_t` stored into a `uint8_t`). -/
def expandRounds (h : HashFn) (prk info : Bytes) : Nat → Bytes → Nat → Outcome (List Bytes)
  | 0, _, _ => .ok []
  | k + 1, prev, round => do
    let t ← hmac h prk (prev ++ info ++ [UInt8.ofNat round])
    let rest ← expandRounds h prk info k t (round + 1)
    pure (t :: rest)

/-- `Hkdf::expand`: `FIZZ_CHECK_EQ(extractedKey.size(), hlen)`, the `255 * hlen` bound, the empty
output, round 1 over `info || 1`, rounds `2 .. numRounds`, then `trimEnd`. -/
def expand (h : HashFn) (extractedKey info : Bytes) (outputBytes : Nat) : Outcome Bytes :=
  let hlen := h.L
  if extractedKey.length ≠ hlen then .error (.check "extractedKey.size() == hlen")
  else if 255 * hlen < outputBytes then .error (.error "Output too long")
  else if outputBytes = 0 then .ok []
  else do
    let numRounds := (outputBytes + hlen - 1) / hlen
    let t1 ← hmac h extractedKey (info ++ [1])
    let rest ← expandRounds h extractedKey info (numRounds - 1) t1 2
    pure ((t1 :: rest).flatten.take outputBytes)

/-- `Hkdf::hkdf`: extract, then expand. -/
def hkdf (h : HashFn) (ikm salt info : Bytes) (outputBytes : Nat) : Outcome Bytes := do
  let prk ← extract h salt ikm
  expand h prk info outputBytes

end Hkdf.Model.Fizz
