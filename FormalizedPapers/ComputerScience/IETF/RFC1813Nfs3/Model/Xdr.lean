/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`eden/fs/nfs/xdr/Xdr.h`, `eden/fs/nfs/xdr/Xdr.cpp` (https://github.com/meta/sapling, commit c1b9fd568745556196c3dcafb9802749ae95c42a):
Copyright (c) Meta Platforms, Inc. and affiliates.
Licensed under the GNU General Public License version 2 (https://www.gnu.org/licenses/old-licenses/gpl-2.0.html).
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude

/-!
# EdenFS XDR codec (`eden/fs/nfs/xdr/Xdr.h`, `Xdr.cpp`)

A transcription of the `XdrTrait` specializations the NFS slice uses. Byte buffers are
lists; `folly::io::Cursor` reads (`readBE`, `pull`, `skip`, `clone`, `readFixedString`)
either consume the bytes or throw `std::out_of_range`, modeled as `none`. Allocation is
assumed to succeed: `std::bad_alloc` from vector and string allocation, `IOBuf` clones or
output growth is not modeled. Under that assumption every failure in this module is
`std::out_of_range`; `EdenNfs.Model.Nfs3` adds the one `RpcParsingError`.
Integers and enums are the raw 32-bit word as a `Nat`: C++ reads an enum through `int32_t`,
so the word `0xffffffff` is `-1` there, but the bytes and the comparisons the code makes
are the same.
-/

namespace EdenNfs.Model

/-- `detail::roundUp`: `(value + 3) & ~3` on `size_t`. Clearing the two low bits of
`value + 3` is `(value + 3) / 4 * 4` whenever `value + 3` does not wrap, which holds for
every length a 32-bit XDR length prefix can carry. -/
def roundUp (n : Nat) : Nat := (n + 3) / 4 * 4

/-- `addPadding`: `roundUp(len) - len` zero bytes. -/
def addPadding (len : Nat) : Bytes := List.replicate (roundUp len - len) 0

/-- `detail::serialize_fixed`: the bytes, then the padding. -/
def serializeFixed (d : Bytes) : Bytes := d ++ addPadding d.length

/-- `detail::serialize_variable` (vectors, strings) and `detail::serialize_iobuf`: the 32-bit
length, then `serialize_fixed`. At 4 GiB or more `serialize_variable` narrows the length
without a check, which `be32` (the length mod 2^32) matches, and `serialize_iobuf` throws
`std::length_error`, which is not modeled; the slice's call sites never produce such data. -/
def serializeVariable (d : Bytes) : Bytes := be32 d.length ++ serializeFixed d

/-- `XdrTrait<bool>::serialize`: the `int32_t` 1 or 0. -/
def serializeBool (b : Bool) : Bytes := be32 (if b then 1 else 0)

/-- `Cursor::skip`. -/
def skip (n : Nat) (bs : Bytes) : Option Bytes :=
  if n ≤ bs.length then some (bs.drop n) else none

/-- `detail::skipPadding`. -/
def skipPadding (len : Nat) (bs : Bytes) : Option Bytes := skip (roundUp len - len) bs

/-- `detail::checkLength`: throws unless `len` bytes remain. -/
def checkLength (len : Nat) (bs : Bytes) : Bool := decide (len ≤ bs.length)

/-- `XdrTrait<bool>::deserialize`: any nonzero `int32_t` is `true`. -/
def deserializeBool (bs : Bytes) : Option (Bool × Bytes) :=
  match rd32 bs with
  | some (v, r) => some (v != 0, r)
  | none => none

/-- `XdrTrait<std::array<uint8_t, N>>::deserialize`: `pull` `N` bytes, then skip the
padding without reading it. -/
def deserializeFixedArray (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  match split? n bs with
  | some (d, r) =>
    match skipPadding n r with
    | some r' => some (d, r')
    | none => none
  | none => none

/-- `XdrTrait<std::array<uint8_t, N>>::serializedSize`: returns `N`. -/
def serializedSizeFixedArray (n : Nat) : Nat := n

/-- `XdrTrait<std::vector<uint8_t>>::deserialize` and `XdrTrait<std::string>::deserialize`:
the length, `checkLength`, the bytes, then skip the padding. No maximum length. -/
def deserializeBytes (bs : Bytes) : Option (Bytes × Bytes) :=
  match rd32 bs with
  | some (len, r) =>
    if checkLength len r then
      match split? len r with
      | some (d, r1) =>
        match skipPadding len r1 with
        | some r2 => some (d, r2)
        | none => none
      | none => none
    else none
  | none => none

/-- `XdrTrait<std::unique_ptr<folly::IOBuf>>::deserialize`: as `deserializeBytes` without
`checkLength`; `Cursor::clone` throws when fewer than `len` bytes remain. -/
def deserializeIOBuf (bs : Bytes) : Option (Bytes × Bytes) :=
  match rd32 bs with
  | some (len, r) =>
    match split? len r with
    | some (d, r1) =>
      match skipPadding len r1 with
      | some r2 => some (d, r2)
      | none => none
    | none => none
  | none => none

/-- `serializedSize` of a vector of bytes, a string, or an `IOBuf`. -/
def serializedSizeBytes (d : Bytes) : Nat := 4 + roundUp d.length

/-- The element loop of `XdrTrait<std::vector<T>>::deserialize` for 4-byte `T`. -/
def deserializeUInts : Nat → Bytes → Option (List Nat × Bytes)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match rd32 bs with
    | some (v, r) =>
      match deserializeUInts k r with
      | some (vs, r') => some (v :: vs, r')
      | none => none
    | none => none

/-- `XdrTrait<std::vector<T>>::deserialize` for 4-byte `T`: the count, `checkCount`
(at most `remaining / 4`), then the elements. No maximum count. -/
def deserializeUIntVector (bs : Bytes) : Option (List Nat × Bytes) :=
  match rd32 bs with
  | some (n, r) => if n ≤ r.length / 4 then deserializeUInts n r else none
  | none => none

end EdenNfs.Model
