/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Bytes

/-!
# Opaque hash functions

RFC 2104 §2 needs only a block length `B`, an output length `L` and the function `H`. The
hash is uninterpreted: no theorem here depends on what `H` computes, only on its output
length when `WF` is assumed.
-/

namespace Hkdf

/-- An iterated hash function as RFC 2104 §2 uses it. -/
structure HashFn where
  /-- Block length in octets (`B`). -/
  B : Nat
  /-- Output length in octets (`L`, RFC 5869 `HashLen`). -/
  L : Nat
  /-- The hash function. -/
  H : Bytes → Bytes

/-- Output-length discipline: `H` returns `L` octets and `0 < L ≤ B` (true of SHA-2). -/
structure HashFn.WF (h : HashFn) : Prop where
  len : ∀ m, (h.H m).length = h.L
  pos : 0 < h.L
  le : h.L ≤ h.B

/-- The three hashes RFC 9180 uses, left uninterpreted. -/
structure HashFamily where
  /-- SHA-256. -/
  sha256 : HashFn
  /-- SHA-384. -/
  sha384 : HashFn
  /-- SHA-512. -/
  sha512 : HashFn

/-- Block and output lengths of SHA-256, SHA-384 and SHA-512 (FIPS 180-4). -/
structure HashFamily.WF (F : HashFamily) : Prop where
  sha256 : F.sha256.WF
  sha384 : F.sha384.WF
  sha512 : F.sha512.WF
  len256 : F.sha256.L = 32
  len384 : F.sha384.L = 48
  len512 : F.sha512.L = 64
  blk256 : F.sha256.B = 64
  blk384 : F.sha384.B = 128
  blk512 : F.sha512.B = 128

end Hkdf
