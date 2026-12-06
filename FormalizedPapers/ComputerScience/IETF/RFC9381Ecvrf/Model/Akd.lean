/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `akd_core/src/ecvrf/ecvrf_impl.rs` from akd (https://github.com/meta/akd), commit `43a60ccf7dfdd8f4b628186410e871192adaf65b`, distributed under the MIT License or the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

- `src/edwards.rs` and `src/field.rs` from curve25519-dalek (https://github.com/dalek-cryptography/curve25519-dalek), commit `5312a0311ec40df95be953eacfa8a11b9a34bc54`, distributed under the BSD 3-Clause License by Isis Lovecruft and Henry de Valence.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9381Ecvrf.Spec.Decode

/-!
# akd's `interpret_hash_value_as_a_point`

A transcription of `interpret_hash_value_as_a_point` in akd v0.13.0
(`akd_core/src/ecvrf/ecvrf_impl.rs`, lines 268-281, at the commit named in the credit block above). The
function rejects a hard-coded set of non-canonical encodings, then calls curve25519-dalek's
`CompressedEdwardsY::decompress` of curve25519-dalek 4 (read at release 4.1.3; the credit block above names the commit).
That decoder departs from RFC 8032 twice: `FieldElement::from_bytes` reads `y` modulo `p` instead
of failing step 1, and step 2 negates the nonnegative root by the sign bit without step 4's
rejection of `x = 0` with sign bit 1. `decodeDalek` transcribes those two steps over the field
arithmetic of `Spec/Decode.lean`; that the field routines (`sqrt_ratio_i` in particular) compute
what `recoverX` computes is an assumption of this model, not a theorem.
-/

namespace Rfc9381.Akd

open Xeddsa

/-- The list `[1u8, 3, 4, 5, 9, 10, 13, 14, 15, 16]` (line 274). -/
def akdList : List Nat := [1, 3, 4, 5, 9, 10, 13, 14, 15, 16]

/-- Lines 272-274: bytes 1 to 30 are 255, byte 31 is 255 or 127, and `(256 - hash[0]) as u8`
is in `akdList`. `(256u16 - h0) as u8` is `(256 - h0) % 256`. -/
def isInvalid (hash : List UInt8) : Bool :=
  ((hash.drop 1).take 30).all (· == 255) &&
    (hash.getD 31 0 == 255 || hash.getD 31 0 == 127) &&
    akdList.contains ((256 - (hash.getD 0 0).toNat) % 256)

/-- curve25519-dalek 4 `CompressedEdwardsY::decompress`: `y` is the low 255 bits read modulo
`p` (`FieldElement::from_bytes`); `sqrt_ratio_i` returns the nonnegative (even) root or fails; the
root is negated when the sign bit is set, with no check for `x = 0`. -/
def decodeDalek (b : List UInt8) : Option (Nat × Nat) :=
  let (y, x0) := splitY b
  let y := y % p
  if b.length == 32 then
    (recoverX y false).map (fun x => (if x0 then (p - x) % p else x, y))
  else none

/-- Lines 268-281: `None` on `isInvalid`, otherwise `decompress`, here `decodeDalek`. The
function takes `[u8; 32]`, so inputs are 32 octets. -/
def interpretPoint (hash : List UInt8) : Option (Nat × Nat) :=
  if isInvalid hash then none else decodeDalek hash

/-- Whether `interpretPoint` returns a point. -/
def interpret (hash : List UInt8) : Bool := (interpretPoint hash).isSome

end Rfc9381.Akd
