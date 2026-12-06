/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.Varint
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude

/-!
# RFC 9000 §19: frame bodies and their decode-time rejections

The frame layouts of Figures 28-43 for the frames this package models, read field by
field with Appendix A.1 `readVarint`, together with the value rules §19 states for
them. A payload is a sequence of complete frames (§12.4), so a field that runs past
the end of the packet payload is a badly formatted frame: FRAME_ENCODING_ERROR
(§20.1). No requirement keyword states that code for a truncated field, so COVERAGE.md
marks it Policy. Where the RFC lets the receiver choose between two codes, the verdict
lists both.
-/

namespace Quic.Spec

/-- The largest offset a stream or the crypto stream can deliver (§19.6, §19.8). -/
def maxStreamOffset : Nat := 2 ^ 62 - 1

/-- The largest Maximum Streams value (§19.11, §19.14, §4.6). -/
def maxStreamsLimit : Nat := 2 ^ 60

/-- The frame bodies modeled here (§19). -/
inductive Frame where
  /-- §19.4 -/
  | resetStream (streamId errorCode finalSize : Nat)
  /-- §19.6 -/
  | crypto (offset : Nat) (data : List UInt8)
  /-- §19.7 -/
  | newToken (token : List UInt8)
  /-- §19.8: the frame type's FIN bit is `fin`. -/
  | stream (streamId offset : Nat) (data : List UInt8) (fin : Bool)
  /-- §19.9 -/
  | maxData (maximumData : Nat)
  /-- §19.10 -/
  | maxStreamData (streamId maximumData : Nat)
  /-- §19.11: type 0x12 (`bidi`) or 0x13. -/
  | maxStreams (bidi : Bool) (maximumStreams : Nat)
  /-- §19.14: type 0x16 (`bidi`) or 0x17. -/
  | streamsBlocked (bidi : Bool) (maximumStreams : Nat)
  /-- §19.15 -/
  | newConnectionId (sequenceNumber retirePriorTo : Nat) (connectionId token : List UInt8)
  /-- §19.19: type 0x1c carries the triggering `frameType`, type 0x1d does not. -/
  | connectionClose (errorCode : Nat) (frameType : Option Nat) (reason : List UInt8)
  deriving DecidableEq, Repr

/-- The outcome of reading one frame body: the frame and the rest of the payload, or a
connection error with the codes the RFC's frame clauses name. §11 also lets an endpoint
use any applicable code or a generic one (PROTOCOL_VIOLATION, INTERNAL_ERROR); that
substitution is not part of the verdict. -/
inductive Verdict where
  | ok (frame : Frame) (rest : List UInt8)
  | error (allowed : List Code)
  deriving DecidableEq, Repr

/-- A field read that fails is a badly formatted frame. -/
def badlyFormatted : Verdict := .error [.FRAME_ENCODING_ERROR]

/-- Figure 28. -/
def parseResetStream (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (streamId, bs) =>
    match readVarint bs with
    | none => badlyFormatted
    | some (errorCode, bs) =>
      match readVarint bs with
      | none => badlyFormatted
      | some (finalSize, bs) => .ok (.resetStream streamId errorCode finalSize) bs

/-- Figure 30 and §19.6: offset plus length at most 2^62 - 1, else FRAME_ENCODING_ERROR
or CRYPTO_BUFFER_EXCEEDED. -/
def parseCrypto (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (offset, bs) =>
    match readVarint bs with
    | none => badlyFormatted
    | some (length, bs) =>
      match EdenNfs.split? length bs with
      | none => badlyFormatted
      | some (data, bs) =>
        if offset + length > maxStreamOffset then
          .error [.FRAME_ENCODING_ERROR, .CRYPTO_BUFFER_EXCEEDED]
        else .ok (.crypto offset data) bs

/-- Figure 31 and §19.7: a client MUST treat an empty Token as FRAME_ENCODING_ERROR. -/
def parseNewToken (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (length, bs) =>
    match EdenNfs.split? length bs with
    | none => badlyFormatted
    | some (token, bs) =>
      if length = 0 then badlyFormatted else .ok (.newToken token) bs

/-- §19.8 OFF bit (0x04 of the frame type): an Offset field, else offset 0. -/
def streamOffset (type : Nat) (bs : List UInt8) : Option (Nat × List UInt8) :=
  if type &&& 0x04 = 0 then some (0, bs) else readVarint bs

/-- §19.8 LEN bit (0x02): a Length field and that many bytes, else the rest of the
payload. -/
def streamData (type : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if type &&& 0x02 = 0 then some (bs, [])
  else match readVarint bs with
    | none => none
    | some (length, bs) => EdenNfs.split? length bs

/-- Figure 32 for a frame type 0x08..0x0f (FIN is bit 0x01); defined for those eight
types only, and every caller passes one of them. Offset plus length at most 2^62 - 1,
else FRAME_ENCODING_ERROR or FLOW_CONTROL_ERROR. -/
def parseStream (type : Nat) (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (streamId, bs) =>
    match streamOffset type bs with
    | none => badlyFormatted
    | some (offset, bs) =>
      match streamData type bs with
      | none => badlyFormatted
      | some (data, bs) =>
        if offset + data.length > maxStreamOffset then
          .error [.FRAME_ENCODING_ERROR, .FLOW_CONTROL_ERROR]
        else .ok (.stream streamId offset data (type &&& 0x01 ≠ 0)) bs

/-- Figure 33. -/
def parseMaxData (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (maximumData, bs) => .ok (.maxData maximumData) bs

/-- Figure 34. -/
def parseMaxStreamData (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (streamId, bs) =>
    match readVarint bs with
    | none => badlyFormatted
    | some (maximumData, bs) => .ok (.maxStreamData streamId maximumData) bs

/-- Figure 35 and §19.11: "Receipt of a frame that permits opening of a stream larger than this limit
MUST be treated as a connection error of type FRAME_ENCODING_ERROR" (2^60 streams); §4.6 agrees
(FRAME_ENCODING_ERROR "if it was received in a frame"). STREAM_LIMIT_ERROR is one of the two codes
§19.14 allows for STREAMS_BLOCKED (`parseStreamsBlocked`), not for MAX_STREAMS. -/
def parseMaxStreams (bidi : Bool) (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (n, bs) => if n > maxStreamsLimit then badlyFormatted else .ok (.maxStreams bidi n) bs

/-- Figure 38 and §19.14: more than 2^60 MUST be STREAM_LIMIT_ERROR or
FRAME_ENCODING_ERROR. -/
def parseStreamsBlocked (bidi : Bool) (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (n, bs) =>
    if n > maxStreamsLimit then .error [.STREAM_LIMIT_ERROR, .FRAME_ENCODING_ERROR]
    else .ok (.streamsBlocked bidi n) bs

/-- Figure 39 and §19.15: Length outside 1..20 and Retire Prior To above Sequence
Number MUST be FRAME_ENCODING_ERROR. -/
def parseNewConnectionId (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (seq, bs) =>
    match readVarint bs with
    | none => badlyFormatted
    | some (rpt, bs) =>
      match bs with
      | [] => badlyFormatted
      | len :: bs =>
        if len.toNat < 1 ∨ len.toNat > 20 then badlyFormatted
        else match EdenNfs.split? len.toNat bs with
          | none => badlyFormatted
          | some (cid, bs) =>
            match EdenNfs.split? 16 bs with
            | none => badlyFormatted
            | some (token, bs) =>
              if rpt > seq then badlyFormatted else .ok (.newConnectionId seq rpt cid token) bs

/-- §19.19 Frame Type field: present (any variable-length integer) only in type 0x1c. -/
def closeFrameType (transport : Bool) (bs : List UInt8) : Option (Option Nat × List UInt8) :=
  if transport then
    match readVarint bs with
    | none => none
    | some (t, bs) => some (some t, bs)
  else some (none, bs)

/-- Figure 43: type 0x1c (`transport`) or 0x1d; the Reason Phrase has the stated
length. -/
def parseConnectionClose (transport : Bool) (bs : List UInt8) : Verdict :=
  match readVarint bs with
  | none => badlyFormatted
  | some (errorCode, bs) =>
    match closeFrameType transport bs with
    | none => badlyFormatted
    | some (frameType, bs) =>
      match readVarint bs with
      | none => badlyFormatted
      | some (length, bs) =>
        match EdenNfs.split? length bs with
        | none => badlyFormatted
        | some (reason, bs) => .ok (.connectionClose errorCode frameType reason) bs

/-! ## Characterization lemmas -/

theorem split?_eq_some_iff {n : Nat} {bs taken rest : List UInt8} :
    EdenNfs.split? n bs = some (taken, rest) ↔ n ≤ bs.length ∧ taken = bs.take n ∧ rest = bs.drop n := by
  unfold EdenNfs.split?
  by_cases hc : n ≤ bs.length
  · rw [if_pos hc]
    constructor
    · intro h
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, rfl, rfl⟩
    · rintro ⟨-, rfl, rfl⟩; rfl
  · rw [if_neg hc]
    constructor
    · intro h; contradiction
    · rintro ⟨hn, -, -⟩; exact absurd hn hc

theorem split?_none_iff {n : Nat} {bs : List UInt8} :
    EdenNfs.split? n bs = none ↔ bs.length < n := by
  constructor
  · intro h
    unfold EdenNfs.split? at h
    by_cases hc : n ≤ bs.length
    · rw [if_pos hc] at h; contradiction
    · omega_nc
  · intro h
    unfold EdenNfs.split?
    rw [if_neg (by omega_nc : ¬ n ≤ bs.length)]

/-- An accepted STREAM frame delivers nothing past 2^62 - 1. -/
theorem parseStream_ok_bound {type : Nat} {bs rest : List UInt8} {sid off : Nat}
    {data : List UInt8} {fin : Bool}
    (h : parseStream type bs = .ok (.stream sid off data fin) rest) :
    off + data.length ≤ maxStreamOffset := by
  unfold parseStream at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Verdict.ok.injEq, Frame.stream.injEq] at h
          obtain ⟨⟨-, rfl, rfl, -⟩, -⟩ := h
          omega_nc

end Quic.Spec
