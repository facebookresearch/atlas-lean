/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `ntp/protocol/extension_fields.go` from meta/time (https://github.com/meta/time), commit `d92aa261e0560976eb0452011c710e35799c91d4`, distributed under the Apache License, Version 2.0 by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Spec.ExtField

/-!
# Model: facebook/time `ntp/protocol/extension_fields.go` and the trailer split

Transcribed at the revision named in the credit block above. Slices are octet lists and Go `int` lengths are
`Nat` (no length here comes near 2^63). `uint16` fields go through `beBytes 2`, which
truncates as Go's conversion does. The `for len(b) > 0` loop takes a fuel argument;
`b.length` is enough because each iteration consumes at least 4 octets.
-/

namespace Ntp.Go

open Ntp.Spec (ExtField)

/-- `ExtensionHeaderSize`: type and length, 4 octets. -/
def extensionHeaderSize : Nat := 4
/-- `ExtensionMinSize`: the smallest field Go accepts, 4 octets. -/
def extensionMinSize : Nat := 4
/-- `ExtensionAlignment`: fields are padded to a multiple of 4 octets. -/
def extensionAlignment : Nat := 4
/-- `ExtensionMaxBodySize = 0xFFFC - ExtensionHeaderSize`. -/
def extensionMaxBodySize : Nat := 0xFFFC - 4
/-- `ExtensionTypeReservedLo`. -/
def extensionTypeReservedLo : Nat := 0xF000

/-- NTS field type `UniqueIdentifier`. -/
def uniqueIdentifier : Nat := 0x0104
/-- NTS field type `NTSCookie`. -/
def ntsCookie : Nat := 0x0204
/-- NTS field type `NTSCookiePlaceholder`. -/
def ntsCookiePlaceholder : Nat := 0x0304
/-- NTS field type `NTSAuthenticator`. -/
def ntsAuthenticator : Nat := 0x0404

/-- Sentinel errors of the package. -/
inductive EFError
  | truncated
  | lengthInvalid
  | bodyTooLarge
  | typeReserved
  deriving DecidableEq, Repr

/-- `padTo(n, align) = (n + align - 1) &^ (align - 1)`. On a non-negative `int`, Go's
`x &^ m` clears the bits of `m`, i.e. `x - (x & m)`. -/
def padTo (n align : Nat) : Nat := (n + align - 1) - ((n + align - 1) &&& (align - 1))

/-- `EncodedSize`: `max(padTo(4 + len(Body), 4), ExtensionMinSize)`. -/
def encodedSize (ef : ExtField) : Nat :=
  max (padTo (extensionHeaderSize + ef.body.length) extensionAlignment) extensionMinSize

/-- `isNTS`: the four RFC 8915 types. -/
def isNTS (t : Nat) : Bool :=
  t == uniqueIdentifier || t == ntsCookie || t == ntsCookiePlaceholder || t == ntsAuthenticator

/-- `isReserved`: `t >= 0xF000`. -/
def isReserved (t : Nat) : Bool := decide (extensionTypeReservedLo ≤ t)

/-- `checkBodySize`. -/
def checkBodySize (ef : ExtField) : Option EFError :=
  if extensionMaxBodySize < ef.body.length then some .bodyTooLarge else none

/-- `validate`: body size, then the reserved range. -/
def validate (ef : ExtField) : Option EFError :=
  match checkBodySize ef with
  | some e => some e
  | none => if isReserved ef.type then some .typeReserved else none

/-- One field as `writeExtensionFields` writes it into a buffer of `EncodedSize` octets:
type, `uint16(flen)`, body, cleared padding. -/
def writeEF (ef : ExtField) : List UInt8 :=
  beBytes 2 ef.type ++ beBytes 2 (encodedSize ef) ++ ef.body ++
    zeros (encodedSize ef - extensionHeaderSize - ef.body.length)

/-- `writeExtensionFields` (no validation). -/
def writeExtensionFields (efs : List ExtField) : List UInt8 := (efs.map writeEF).flatten

/-- `encodeExtensionFields`: faithful re-serialization, body-size check only. -/
def encodeExtensionFields (efs : List ExtField) : Except EFError (List UInt8) :=
  match efs.findSome? checkBodySize with
  | some e => .error e
  | none => .ok (writeExtensionFields efs)

/-- `MarshalExtensionFields`: strict outbound encoder, every field validated first. -/
def marshalExtensionFields (efs : List ExtField) : Except EFError (List UInt8) :=
  match efs.findSome? validate with
  | some e => .error e
  | none => encodeExtensionFields efs

/-- The `parseExtensionFields` loop: fields so far, octets consumed, and the error where
framing stopped (`none` when all of `b` framed). -/
def parseLoop : Nat → List UInt8 → List ExtField → Nat → List ExtField × Nat × Option EFError
  | _, [], acc, off => (acc, off, none)
  | 0, _ :: _, acc, off => (acc, off, some .truncated)
  | fuel + 1, b@(_ :: _), acc, off =>
    if b.length < extensionHeaderSize then (acc, off, some .truncated)
    else
      let ftype := beNat (b.take 2)
      let flen := beNat ((b.drop 2).take 2)
      if flen < extensionMinSize || flen % extensionAlignment != 0 then
        (acc, off, some .lengthInvalid)
      else if b.length < flen then (acc, off, some .truncated)
      else parseLoop fuel (b.drop flen) (acc ++ [⟨ftype, (b.take flen).drop 4⟩]) (off + flen)

/-- `parseExtensionFields`. -/
def parseExtensionFields (b : List UInt8) : List ExtField × Nat × Option EFError :=
  parseLoop b.length b [] 0

/-- `ParseExtensionFields`: the fields, or the error. -/
def ParseExtensionFields (b : List UInt8) : Except EFError (List ExtField) :=
  match parseExtensionFields b with
  | (efs, _, none) => .ok efs
  | (_, _, some e) => .error e

/-- `isLegacyMAC` (packet.go): a 4-octet crypto-NAK with key ID zero, or 20 or 24 octets. -/
def isLegacyMAC (b : List UInt8) : Bool :=
  if b.length = 4 then beNat b == 0 else b.length == 20 || b.length == 24

/-- `namesNTSFieldType`: the four octets where framing stopped name an NTS type. -/
def namesNTSFieldType (b : List UInt8) : Bool :=
  if b.length < extensionHeaderSize then false else isNTS (beNat (b.take 2))

/-- `HasNTSField`. -/
def hasNTSField (efs : List ExtField) : Bool := efs.any (fun e => isNTS e.type)

/-- `splitTrailer` (packet.go): fields and an optional legacy MAC, or the parse error. -/
def splitTrailer (b : List UInt8) : Except EFError (List ExtField × Option (List UInt8)) :=
  match parseExtensionFields b with
  | (efs, _, none) => .ok (efs, none)
  | (efs, parsed, some e) =>
    let tail := b.drop parsed
    if namesNTSFieldType tail || hasNTSField efs then .error e
    else if isLegacyMAC b then .ok ([], some b)
    else if isLegacyMAC tail then .ok (efs, some tail)
    else .error e

end Ntp.Go
