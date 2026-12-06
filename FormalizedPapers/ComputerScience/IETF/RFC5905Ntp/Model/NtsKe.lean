/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `ntp/ntske/records.go` and `ntp/ntske/server.go` from meta/time (https://github.com/meta/time), commit `d92aa261e0560976eb0452011c710e35799c91d4`, distributed under the Apache License, Version 2.0 by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Spec.NtsKe
import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.Nts

/-!
# Model: facebook/time NTS-KE records and server validation

`ntp/ntske/records.go` (`MarshalRecords`, `Parse`, `ParseUint16s`; `Marshal` is not modeled
separately, since it makes the same two checks and writes the same octets as `MarshalRecords`
on a one-element list) and, from
`ntp/ntske/server.go`, `readMessage`, `validateRequest`, `buildResponse`'s record layout,
`exporterContext` and the cookie-count and AEAD defaults, at the revision named in the credit block above. `uint16` bit operations are `Nat` bit operations on values below
2^16. The TLS stream is the list of octets the client sends; `io.ReadFull` fails when
fewer octets remain than it asks for.
-/

namespace Ntp.Go

open Ntp.Spec (Record)

/-- `criticalBit`: the high bit of the record type word. -/
def criticalBit : Nat := 0x8000
/-- `typeMask`: the record type without the Critical Bit. -/
def typeMask : Nat := 0x7FFF
/-- `maxBodyLen`: the largest body a 16-bit length can describe. -/
def maxBodyLen : Nat := 0xFFFF
/-- `recordHeaderLen`: type and length, 4 octets. -/
def recordHeaderLen : Nat := 4

/-- `maxMessageSize`: 64 KiB. -/
def maxMessageSize : Nat := 64 * 1024

/-- Sentinel errors of records.go. -/
inductive KeError
  | headerTruncated
  | bodyTruncated
  | bodyTooLarge
  | typeTooLarge
  | oddLengthBody
  deriving DecidableEq, Repr

/-- The header's first word: `r.Type & typeMask`, with `criticalBit` or-ed in. -/
def typeWord (r : Record) : Nat :=
  if r.critical then (r.type &&& typeMask) ||| criticalBit else r.type &&& typeMask

/-- `MarshalRecords`: every record is checked (body length, then type) before any is
written. -/
def marshalRecords (rs : List Record) : Except KeError (List UInt8) :=
  match rs.findSome? (fun r =>
      if maxBodyLen < r.body.length then some KeError.bodyTooLarge
      else if typeMask < r.type then some KeError.typeTooLarge else none) with
  | some e => .error e
  | none => .ok (rs.map (fun r => beBytes 2 (typeWord r) ++ beBytes 2 r.body.length ++ r.body)).flatten

/-- The `Parse` loop; `fuel` bounds it (each record is at least 4 octets). -/
def recordLoop : Nat → List UInt8 → List Record → Except KeError (List Record)
  | _, [], acc => .ok acc
  | 0, _ :: _, _ => .error .headerTruncated
  | fuel + 1, b@(_ :: _), acc =>
    if b.length < recordHeaderLen then .error .headerTruncated
    else
      let tw := beNat (b.take 2)
      let bodyLen := beNat ((b.drop 2).take 2)
      if b.length < recordHeaderLen + bodyLen then .error .bodyTruncated
      else recordLoop fuel (b.drop (recordHeaderLen + bodyLen))
        (acc ++ [⟨tw &&& criticalBit != 0, tw &&& typeMask, (b.drop recordHeaderLen).take bodyLen⟩])

/-- `Parse`. -/
def parseRecords (b : List UInt8) : Except KeError (List Record) := recordLoop b.length b []

/-- `ParseUint16s`. -/
def parseUint16s (b : List UInt8) : Except KeError (List Nat) :=
  if b.length % 2 ≠ 0 then .error .oddLengthBody else .ok (go b)
where
  /-- Big-endian 16-bit words, two octets at a time. -/
  go : List UInt8 → List Nat
    | a :: c :: rest => beNat [a, c] :: go rest
    | _ => []

/-- The read loop of `readMessage(r, maxCap)`: read a header and a body at a time until a record whose type
(Critical Bit masked off) is End of Message, never accepting more than `maxCap` octets in
total, then `Parse` what was read. Also returns the unread rest of the stream. -/
def readLoop : Nat → List UInt8 → List UInt8 → Nat → Nat →
    Except KeError (List Record × List UInt8)
  | 0, _, _, _, _ => .error .headerTruncated
  | fuel + 1, s, buf, total, maxCap =>
    if s.length < recordHeaderLen then .error .headerTruncated
    else
      let header := s.take recordHeaderLen
      let bodyLen := beNat ((header.drop 2).take 2)
      let total' := total + recordHeaderLen + bodyLen
      if maxCap < total' then .error .bodyTooLarge
      else if (s.drop recordHeaderLen).length < bodyLen then .error .bodyTruncated
      else
        let buf' := buf ++ header ++ (s.drop recordHeaderLen).take bodyLen
        let rest := s.drop (recordHeaderLen + bodyLen)
        if beNat (header.take 2) &&& typeMask = 0 then
          match parseRecords buf' with
          | .ok rs => .ok (rs, rest)
          | .error e => .error e
        else readLoop fuel rest buf' total' maxCap

/-- `readMessage(r, maxCap)`: `readLoop` with fuel above the stream length. -/
def readMessage (s : List UInt8) (maxCap : Nat) : Except KeError (List Record × List UInt8) :=
  readLoop (s.length + 1) s [] 0 maxCap

/-- `validateRequest`'s local variables. -/
structure KeState where
  /-- A Next Protocol record was seen. -/
  sawNextProto : Bool
  /-- An End of Message record was seen. -/
  sawEOM : Bool
  /-- An AEAD Algorithm Negotiation record was seen. -/
  sawAEAD : Bool
  /-- The client's AEAD ids, in order. -/
  clientAEAD : List Nat
  /-- The Next Protocol list includes NTPv4 (id 0). -/
  ntpv4 : Bool
  /-- The request carried the compliant AES-128-GCM-SIV export record. -/
  compliant : Bool
  deriving DecidableEq, Repr

/-- The state before the first record. -/
def KeState.init : KeState := ⟨false, false, false, [], false, false⟩

/-- The record loop of `validateRequest`; an error carries the NTS-KE error code. Only the
default branch reads the Critical Bit (server.go:287-292); the AEAD branch (272-281), like
every other named type, takes a record with or without it. -/
def validateLoop : List Record → KeState → Except Nat KeState
  | [], st => .ok st
  | r :: rs, st =>
    if r.type = 0 then validateLoop rs { st with sawEOM := true }
    else if r.type = 1 then
      if st.sawNextProto then .error 1
      else
        match parseUint16s r.body with
        | .error _ => .error 1
        | .ok ids =>
          validateLoop rs { st with sawNextProto := true, ntpv4 := st.ntpv4 || decide (0 ∈ ids) }
    else if r.type = 4 then
      if st.sawAEAD then .error 1
      else
        match parseUint16s r.body with
        | .error _ => .error 1
        | .ok ids => validateLoop rs { st with sawAEAD := true, clientAEAD := ids }
    else if r.type = 1024 then validateLoop rs { st with compliant := true }
    else if r.type = 2 ∨ r.type = 3 ∨ r.type = 5 ∨ r.type = 6 ∨ r.type = 7 then
      validateLoop rs st
    else if r.critical then .error 0
    else validateLoop rs st

/-- `supportedAEAD()` with `SupportedAEAD` unset: 30, 15, 17. -/
def defaultSupportedAEAD : List Nat := [30, 15, 17]

/-- `validateRequest`: the client's first AEAD preference that is supported and has a
known key length, and the compliant-export flag; or an error code. -/
def validateRequest (supported : List Nat) (rs : List Record) : Except Nat (Nat × Bool) :=
  match validateLoop rs KeState.init with
  | .error c => .error c
  | .ok st =>
    if !st.sawEOM then .error 1
    else if !st.sawNextProto || !st.ntpv4 then .error 1
    else if !st.sawAEAD then .error 1
    else if st.clientAEAD.isEmpty then .error 1
    else
      match st.clientAEAD.find? (fun id => decide (id ∈ supported) && (aeadIDToKeyLen id).isSome) with
      | some id => .ok (id, st.compliant)
      | none => .error 1

/-- `cookieCount()`: `Server.Cookies`, 8 when unset, at most 32. -/
def cookieCount (cookies : Nat) : Nat := min (if cookies = 0 then 8 else cookies) 32

/-- `buildResponse`'s records, with the sealed cookies, server name and port given. Each
record carries the Critical Bit of the constructor Go builds it with (records.go:167-225):
set by `NewNextProtocol` and `NewEndOfMessage`, unset by the others. `NewAEADAlgorithm`
(records.go:195-200, called at server.go:345) leaves it unset ("The Critical Bit MAY be set;
it is left unset here."), as RFC 8915 §4.1.5 allows: "The Critical Bit MAY be set." -/
def buildResponse (aead : Nat) (compliant : Bool) (server : List UInt8) (port : Nat)
    (cookies : List (List UInt8)) : List Record :=
  [⟨true, 1, beBytes 2 0⟩, ⟨false, 4, beBytes 2 aead⟩] ++
    (if compliant && decide (aead = 30) then [⟨false, 1024, []⟩] else []) ++
    (if server.isEmpty then [] else [⟨false, 6, server⟩]) ++
    (if port = 0 then [] else [⟨false, 7, beBytes 2 port⟩]) ++
    cookies.map (fun c => ⟨false, 5, c⟩) ++ [⟨true, 0, []⟩]

/-- `exporterContext(aeadID, direction)`: `[Next Protocol:2][AEAD:2][direction:1]`. -/
def exporterContext (aead : Nat) (direction : UInt8) : List UInt8 :=
  beBytes 2 0 ++ beBytes 2 aead ++ [direction]

end Ntp.Go
