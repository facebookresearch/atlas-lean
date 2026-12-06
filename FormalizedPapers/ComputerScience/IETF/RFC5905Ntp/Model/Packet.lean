/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `ntp/protocol/packet.go` and `ntp/protocol/extension_fields.go` from meta/time (https://github.com/meta/time), commit `d92aa261e0560976eb0452011c710e35799c91d4`, distributed under the Apache License, Version 2.0 by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.ExtField

/-!
# Model: facebook/time `ntp/protocol/packet.go` and `ntp.go`

Transcribed at the revision named in the credit block above. `uint32` header words are `Nat`: `readHeader`
produces values below 2^32 and `putHeader` writes the low 32 bits, as `PutUint32` of a
`uint32` does. `int8` poll and precision are kept as their octets (`byte(p.Poll)`,
`int8(src[2])` are bit casts). `time.Time` is abstracted to `t.UnixNano()`, an `int64`.
-/

namespace Ntp.Go

open Ntp.Spec (ExtField)

/-- `PacketSizeBytes`. -/
def packetSizeBytes : Nat := 48

/-- `protocol.Packet`. -/
structure Packet where
  /-- LI, VN and Mode in one octet. -/
  settings : UInt8
  /-- Stratum. -/
  stratum : UInt8
  /-- Poll. -/
  poll : UInt8
  /-- Precision. -/
  precision : UInt8
  /-- Root Delay. -/
  rootDelay : Nat
  /-- Root Dispersion. -/
  rootDispersion : Nat
  /-- Reference ID. -/
  referenceID : Nat
  /-- Reference Timestamp, seconds. -/
  refTimeSec : Nat
  /-- Reference Timestamp, fraction. -/
  refTimeFrac : Nat
  /-- Origin Timestamp, seconds. -/
  origTimeSec : Nat
  /-- Origin Timestamp, fraction. -/
  origTimeFrac : Nat
  /-- Receive Timestamp, seconds. -/
  rxTimeSec : Nat
  /-- Receive Timestamp, fraction. -/
  rxTimeFrac : Nat
  /-- Transmit Timestamp, seconds. -/
  txTimeSec : Nat
  /-- Transmit Timestamp, fraction. -/
  txTimeFrac : Nat
  /-- The extension fields. -/
  extensionFields : List ExtField
  /-- The legacy MAC, if any. -/
  mac : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The zero `Packet{}`. -/
def Packet.zero : Packet :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], none⟩

/-- `putHeader`: the 48 header octets in wire order. -/
def Packet.putHeader (p : Packet) : List UInt8 :=
  [p.settings, p.stratum, p.poll, p.precision] ++ beBytes 4 p.rootDelay ++
  beBytes 4 p.rootDispersion ++ beBytes 4 p.referenceID ++ beBytes 4 p.refTimeSec ++
  beBytes 4 p.refTimeFrac ++ beBytes 4 p.origTimeSec ++ beBytes 4 p.origTimeFrac ++
  beBytes 4 p.rxTimeSec ++ beBytes 4 p.rxTimeFrac ++ beBytes 4 p.txTimeSec ++
  beBytes 4 p.txTimeFrac

/-- `binary.BigEndian.Uint32(src[i:i+4])`. -/
def be32At (src : List UInt8) (i : Nat) : Nat := beNat ((src.drop i).take 4)

/-- `readHeader`; callers pass at least `PacketSizeBytes` octets. -/
def Packet.readHeader (p : Packet) (src : List UInt8) : Packet :=
  { p with
    settings := src.getD 0 0, stratum := src.getD 1 0, poll := src.getD 2 0,
    precision := src.getD 3 0, rootDelay := be32At src 4, rootDispersion := be32At src 8,
    referenceID := be32At src 12, refTimeSec := be32At src 16, refTimeFrac := be32At src 20,
    origTimeSec := be32At src 24, origTimeFrac := be32At src 28, rxTimeSec := be32At src 32,
    rxTimeFrac := be32At src 36, txTimeSec := be32At src 40, txTimeFrac := be32At src 44 }

/-- `ValidSettingsFormat`: LI 0 or 3, VN 1 to 4, Mode 3, extracted with `uint8` shifts.
(`decide (a = b)` stands for Go's `==`: core's `BEq UInt8` goes through `Classical`.) -/
def validSettingsFormat (settings : UInt8) : Bool :=
  let l := settings >>> 6
  let v := (settings <<< 2) >>> 5
  let m := (settings <<< 5) >>> 5
  (decide (l = 0) || decide (l = 3)) && (1 ≤ v && v ≤ 4) && decide (m = 3)

/-- `generateResponse` (`ntp/responder/server/server.go`): `vn := request.Settings & 0x38`,
`response.Settings = vn + 4`. -/
def responseSettings (request : UInt8) : UInt8 := (request &&& 0x38) + 4

/-- Errors of `UnmarshalBinary`. -/
inductive UnmarshalError
  | tooShort
  | trailer (e : EFError)
  deriving DecidableEq, Repr

/-- `UnmarshalBinary`. -/
def unmarshalBinary (b : List UInt8) : Except UnmarshalError Packet :=
  if b.length < packetSizeBytes then .error .tooShort
  else
    let p := Packet.zero.readHeader b
    if b.length = packetSizeBytes then .ok p
    else
      match splitTrailer (b.drop packetSizeBytes) with
      | .ok (efs, mac) => .ok { p with extensionFields := efs, mac := mac }
      | .error e => .error (.trailer e)

/-- Errors of `AssociatedData`. -/
inductive ADError
  | outOfRange
  | field (e : EFError)
  deriving DecidableEq, Repr

/-- `AssociatedData(n)`: the header and the first `n` fields, re-serialized. -/
def Packet.associatedData (p : Packet) (n : Nat) : Except ADError (List UInt8) :=
  if p.extensionFields.length < n then .error .outOfRange
  else
    match (p.extensionFields.take n).findSome? checkBodySize with
    | some e => .error (.field e)
    | none => .ok (p.putHeader ++ writeExtensionFields (p.extensionFields.take n))

/-- `Bytes`: header and validated fields; the legacy MAC is never written. -/
def Packet.bytes (p : Packet) : Except EFError (List UInt8) :=
  if p.extensionFields.isEmpty then .ok p.putHeader
  else
    match p.extensionFields.findSome? validate with
    | some e => .error e
    | none => .ok (p.putHeader ++ writeExtensionFields p.extensionFields)

/-! ## `ntp.go`: NTP timestamps from and to Unix time -/

/-- `int64` two's-complement wraparound. -/
def wrap64 (x : Int) : Int := (x + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

/-- Go's `uint32(x)` for an `int64` `x`: the low 32 bits. -/
def uint32Of (x : Int) : Nat := (x % 2 ^ 32).toNat

/-- `NanosecondsToUnix`. -/
def nanosecondsToUnix : Int := 2208988800000000000

/-- `time.Second.Nanoseconds()`. -/
def second : Int := 1000000000

/-- `Time(t)` for `t.UnixNano() = unixNano`: `int64` arithmetic, `/` truncating toward
zero, `<<` wrapping, then `uint32` conversions. -/
def time (unixNano : Int) : Nat × Nat :=
  let nsec := wrap64 (unixNano + nanosecondsToUnix)
  let sec := nsec.tdiv second
  (uint32Of sec,
    uint32Of ((wrap64 (wrap64 (nsec - wrap64 (sec * second)) * 2 ^ 32)).tdiv second))

/-- `Unix(seconds, fractions)` as the Unix nanoseconds of the returned `time.Time`:
`time.Unix(secs, nanos)` with `nanos = (int64(fractions) * 1e9) >> 32`. Neither product
can overflow `int64`. -/
def unix (seconds fractions : Nat) : Int :=
  let secs := (seconds : Int) - nanosecondsToUnix.tdiv second
  let nanos := ((fractions : Int) * second) >>> 32
  secs * second + nanos

end Ntp.Go
