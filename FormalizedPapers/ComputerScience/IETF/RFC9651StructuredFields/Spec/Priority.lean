/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Parse
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint

/-!
# Extensible priorities (RFC 9218 Sections 4, 5, 7)

The Priority field and the PRIORITY_UPDATE Priority Field Value are Dictionaries (Section 4).
Where the Dictionary parses, unknown parameters, out-of-range values and values of unexpected
types MUST be ignored; `u` is an Integer 0-7 defaulting to 3 (Section 4.1) and `i` is a Boolean
defaulting to false (Section 4.2). Parameters attached to a member do not change its value.

RFC 9218 cites RFC 8941, so the receivers below parse with the RFC 8941 profile. A receiver whose
parser was upgraded to RFC 9651 also accepts Date and Display String members, which Section 4
then ignores (RFC 9651 Section 2.4 describes this upgrade effect); `priorityOfField .rfc9651`
gives that reading.
-/

namespace StructuredFields.Spec

/-- RFC 9218 priority parameters. -/
structure Priority where
  /-- `u`, the urgency (0 to 7). -/
  urgency : Nat
  /-- `i`, incremental delivery. -/
  incremental : Bool
  deriving DecidableEq, Repr

/-- The defaults of RFC 9218 Sections 4.1 and 4.2: urgency 3, not incremental. -/
def Priority.default : Priority := ⟨3, false⟩

/-- The key `u`. -/
def keyU : Key := [0x75]
/-- The key `i`. -/
def keyI : Key := [0x69]

/-- Section 4 with Sections 4.1-4.2: read `u` and `i` from a parsed Dictionary. -/
def priorityOfDict (d : Dict) : Priority :=
  { urgency :=
      match lookupKey d keyU with
      | some (.item ⟨.integer v, _⟩) => if 0 ≤ v && v ≤ 7 then v.toNat else 3
      | _ => 3
    incremental :=
      match lookupKey d keyI with
      | some (.item ⟨.boolean b, _⟩) => b
      | _ => false }

/-- A Priority field value or Priority Field Value: `none` when the Dictionary fails to parse
(the field is then ignored, Section 4.2 of RFC 9651; a PRIORITY_UPDATE MAY then be a
connection error, Section 7). -/
def priorityOfField (p : Profile) (s : Bytes) : Option Priority :=
  (parseDict { profile := p } s).map priorityOfDict

/-- RFC 9113 error codes used by Section 7.1. -/
inductive H2Error where
  | protocolError
  | frameSizeError
  deriving DecidableEq, Repr

/-- Receiver decision for an HTTP/2 PRIORITY_UPDATE frame at a server. -/
inductive H2Update where
  /-- A connection error the RFCs require. -/
  | connectionError (e : H2Error)
  /-- The Priority Field Value parsed; apply this priority to the stream. -/
  | apply (stream : Nat) (p : Priority)
  /-- The Priority Field Value failed to parse; the receiver MAY treat this as a connection
  error of type PROTOCOL_ERROR (Section 7). -/
  | unparsable (stream : Nat)
  deriving DecidableEq, Repr

/-- A 31-bit stream identifier read from four octets, ignoring the reserved high bit. -/
def uint31 (b0 b1 b2 b3 : UInt8) : Nat :=
  ((b0.toNat % 128) * 256 + b1.toNat) * 65536 + b2.toNat * 256 + b3.toNat

/-- RFC 9218 Section 7.1 for a frame with Stream Identifier `frameStream` and payload `payload`
(Length is `payload.length`), at a server, without stream-state context: the concurrency-limit,
push-stream and client-receipt rules of Section 7.1 are out of scope (COVERAGE.md). A payload
shorter than the 4-octet Prioritized Stream ID is a
FRAME_SIZE_ERROR (RFC 9113 Section 4.2: too small to contain mandatory frame data); an empty
Priority Field Value is an empty Dictionary, meaning all defaults. -/
def h2PriorityUpdate (frameStream : Nat) (payload : Bytes) : H2Update :=
  if frameStream ≠ 0 then .connectionError .protocolError
  else
    match payload with
    | b0 :: b1 :: b2 :: b3 :: value =>
      let sid := uint31 b0 b1 b2 b3
      if sid = 0 then .connectionError .protocolError
      else
        match priorityOfField .rfc8941 value with
        | some p => .apply sid p
        | none => .unparsable sid
    | _ => .connectionError .frameSizeError

/-- RFC 9000 Section 16 variable-length integer: value and remaining octets. This is the decoder of
the RFC 9000 development, `Quic.Spec.readVarint`. -/
abbrev decodeVarint : Bytes → Option (Nat × Bytes) := Quic.Spec.readVarint

/-- Receiver decision for an HTTP/3 PRIORITY_UPDATE (type 0xF0700) at a server, on the frame
payload only: the stream placement, element-ID and client-receipt rules of Section 7.2 are out of
scope (COVERAGE.md). -/
inductive H3Update where
  /-- The payload does not hold a Prioritized Element ID (RFC 9114 Section 7.1: a frame whose
  payload does not match its length is H3_FRAME_ERROR). -/
  | frameError
  | apply (element : Nat) (p : Priority)
  /-- MAY be treated as a connection error of type H3_GENERAL_PROTOCOL_ERROR (Section 7). -/
  | unparsable (element : Nat)
  deriving DecidableEq, Repr

/-- HTTP/3 connection error codes for a PRIORITY_UPDATE. -/
inductive H3Code where
  | frameError
  | generalProtocolError
  deriving DecidableEq, Repr

/-- The connection error code for each outcome: H3_FRAME_ERROR is required when the payload holds
no Prioritized Element ID (RFC 9114 Section 7.1); H3_GENERAL_PROTOCOL_ERROR is the only code
Section 7 permits for an unparsable Priority Field Value (and then only as a MAY). -/
def h3ErrorCode : H3Update → Option H3Code
  | .frameError => some .frameError
  | .unparsable _ => some .generalProtocolError
  | .apply _ _ => none

/-- RFC 9218 Section 7.2 for an HTTP/3 PRIORITY_UPDATE payload: the Prioritized Element ID, then the
Priority Field Value. -/
def h3PriorityUpdate (payload : Bytes) : H3Update :=
  match decodeVarint payload with
  | none => .frameError
  | some (id, value) =>
    match priorityOfField .rfc8941 value with
    | some p => .apply id p
    | none => .unparsable id

end StructuredFields.Spec
