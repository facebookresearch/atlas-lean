/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Codec
import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Window

/-!
# Frame payload rules and SETTINGS values (RFC 9113 §4.1, §4.2, §6.1-§6.10, §6.5.2)

A specification layer only; no implementation is modeled here.

* `Spec.payload` is the per-type payload contract of §6.1-§6.9 for one complete frame whose
  length the receiver has already checked against SETTINGS_MAX_FRAME_SIZE (§4.2): which frames
  are accepted, what an accepted frame carries, and an error code for a rejected one. It answers
  only when the payload has exactly the length the header announces (§4.1), and `none`
  otherwise; `Spec.payloadUnchecked` is the same decision without that check. Frames of
  an unknown type are accepted and carry nothing (§4.1: "Implementations MUST ignore and discard
  frames of unknown types").
* `Spec.settingError` is the §6.5.2 error, if any, caused by one received setting.

Error codes follow the first clause that applies in `Spec.payload`'s own order. Several clauses
can apply to one malformed frame (a PADDED HEADERS frame with the PRIORITY flag whose padding
leaves no room for the priority fields is too small to contain mandatory data, §4.2, and its
padding may also fail §6.2), and §5.4.1 lets an endpoint treat a stream error as a connection
error, so the theorems here are stated about acceptance and accepted contents.

Out of scope: stream states (§5.1), so "idle" in §6.6's illegal-stream rule, RST_STREAM on an
idle stream (§6.4) and the role checks of §8.4 (a server receiving PUSH_PROMISE, a client that
disabled push) are not checked; only the role-independent part of §6.6, that a promised stream
is a nonzero even identifier (§5.1.1: "Streams initiated by a server MUST use even-numbered
stream identifiers"), is. The GOAWAY and RST_STREAM error codes and the GOAWAY debug data are not
interpreted. Settings defined outside RFC 9113 are unknown here and therefore ignored.
-/

set_option autoImplicit false

namespace ProxygenH2

/-- Frame type `PRIORITY` (2, §6.3). The flag of the same name is `PRIORITY`. -/
def priorityType : UInt8 := 2
/-- Frame type `RST_STREAM` (3, §6.4). -/
def rstStreamType : UInt8 := 3
/-- Frame type `PING` (6, §6.7). -/
def pingType : UInt8 := 6
/-- Frame type `GOAWAY` (7, §6.8). -/
def goawayType : UInt8 := 7
/-- Frame type `WINDOW_UPDATE` (8, §6.9). -/
def windowUpdateType : UInt8 := 8
/-- Flag `ACK` (0x1) of SETTINGS (§6.5) and PING (§6.7). -/
def ackFlag : UInt8 := 0x1

namespace Spec

/-- Whether a flag bit is set. -/
def hasFlag (flags f : UInt8) : Bool := decide (flags &&& f ≠ 0)

/-- Whether every octet is zero. -/
def allZero : List UInt8 → Bool
  | [] => true
  | b :: bs => decide (b = 0) && allZero bs

/-- §6.5.2: the error a received setting causes, if any. `client` says whether the receiver is
a client. SETTINGS_ENABLE_PUSH (0x2) must be 0 or 1, and a client must reject 1;
SETTINGS_INITIAL_WINDOW_SIZE (0x4) above `2^31 - 1` is a FLOW_CONTROL_ERROR;
SETTINGS_MAX_FRAME_SIZE (0x5) outside `2^14 .. 2^24 - 1` is a PROTOCOL_ERROR.
SETTINGS_HEADER_TABLE_SIZE (0x1), SETTINGS_MAX_CONCURRENT_STREAMS (0x3) and
SETTINGS_MAX_HEADER_LIST_SIZE (0x6) accept every value, and unknown identifiers are ignored. -/
def settingError (client : Bool) (id v : Nat) : Option ErrorCode :=
  if id = 2 then (if v > 1 ∨ (client = true ∧ v = 1) then some .protocolError else none)
  else if id = 4 then (if initialWindowValid v then none else some .flowControlError)
  else if id = 5 then (if maxFrameSizeValid v then none else some .protocolError)
  else none

/-- What an accepted payload carries. `data n` and `fragment n` give the length of DATA's data
or of a field block fragment, after the Pad Length field, the priority fields and the padding;
`promise q n` is a PUSH_PROMISE's promised stream and fragment length; `settings ack count`
counts the 6-octet parameters; `windowUpdate i` is the increment. -/
inductive Payload where
  | data (len : Nat)
  | fragment (len : Nat)
  | promise (promised : Nat) (len : Nat)
  | settings (ack : Bool) (count : Nat)
  | rstStream
  | ping
  | goaway
  | windowUpdate (increment : Nat)
  | priority
  | other
  deriving DecidableEq, Repr

/-- Whether the PADDED flag applies: it is defined for DATA (§6.1), HEADERS (§6.2) and
PUSH_PROMISE (§6.6) only. -/
def padded (h : FrameHeader) : Bool :=
  hasFlag h.flags PADDED && (decide (h.type = DATA) || decide (h.type = HEADERS) ||
    decide (h.type = pushPromise))

/-- The octets before the fragment or data: the Pad Length field, the §6.2 priority fields
(5 octets, HEADERS with the PRIORITY flag) and the §6.6 promised stream identifier (4 octets). -/
def prefixLen (h : FrameHeader) : Nat :=
  (if padded h then 1 else 0) +
  (if h.type = HEADERS ∧ hasFlag h.flags PRIORITY = true then 5 else 0) +
  (if h.type = pushPromise then 4 else 0)

/-- Big-endian 31-bit value of four octets, ignoring the reserved high bit (§6.6, §6.9). -/
def uint31 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat % 128 * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 + b3.toNat

/-- The Pad Length field's value, or 0 when the PADDED flag does not apply. -/
def padLen (h : FrameHeader) (p : List UInt8) : Nat := if padded h then (p.headD 0).toNat else 0

/-- §6.6: PUSH_PROMISE's Promised Stream ID, after the Pad Length field if there is one. -/
def promisedStream (h : FrameHeader) (p : List UInt8) : Nat :=
  let o := if padded h then 1 else 0
  uint31 (p.getD o 0) (p.getD (o + 1) 0) (p.getD (o + 2) 0) (p.getD (o + 3) 0)

theorem uint31_lt (b0 b1 b2 b3 : UInt8) : uint31 b0 b1 b2 b3 < 2 ^ 31 := by
  have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have : b0.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  unfold uint31; omega

/-- §6.9: WINDOW_UPDATE's Window Size Increment. -/
def windowIncrement (p : List UInt8) : Nat := uint31 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0)

/-- DATA (§6.1), HEADERS (§6.2) and PUSH_PROMISE (§6.6) payloads; see `payload`. -/
def fieldPayload (strictPadding : Bool) (h : FrameHeader) (p : List UInt8) :
    Except ErrorCode Payload :=
  if h.stream = 0 then .error .protocolError
  else if h.length < prefixLen h then .error .frameSizeError
  else if padded h = true ∧ h.length ≤ padLen h p then .error .protocolError
  else if h.length - prefixLen h < padLen h p then .error .frameSizeError
  else if strictPadding && !allZero (p.drop (h.length - padLen h p)) then .error .protocolError
  else
    let n := h.length - prefixLen h - padLen h p
    match h.type.toNat with
    | 0 => .ok (.data n)
    | 1 => .ok (.fragment n)
    | _ =>
      let q := promisedStream h p
      if q = 0 ∨ q % 2 = 1 then .error .protocolError else .ok (.promise q n)

/-- §4.2 and §6.1-§6.9 for one complete frame, assuming `p` holds the `h.length` payload octets;
`payload` checks that assumption.
`strictPadding` selects the §6.1 option "A receiver ... MAY treat non-zero padding as a
connection error (Section 5.4.1) of type PROTOCOL_ERROR".

* DATA, HEADERS, PUSH_PROMISE (`fieldPayload`): stream 0 is a PROTOCOL_ERROR (§6.1, §6.2, §6.6);
  a frame too short for its Pad Length field, priority fields or promised stream is a
  FRAME_SIZE_ERROR (§4.2); padding as long as the frame payload or longer is a PROTOCOL_ERROR
  (§6.1, §6.2, §6.6); shorter padding that leaves no room for the priority fields or promised
  stream makes the frame too small for its mandatory data, a FRAME_SIZE_ERROR (§4.2); a promised
  stream that is zero or odd is a PROTOCOL_ERROR (§6.6, §5.1.1).
* CONTINUATION on stream 0 is a PROTOCOL_ERROR (§6.10).
* SETTINGS: a nonzero stream is a PROTOCOL_ERROR; with ACK the length must be 0, otherwise a
  multiple of 6, else FRAME_SIZE_ERROR (§6.5).
* RST_STREAM: length 4, else FRAME_SIZE_ERROR; stream 0 is a PROTOCOL_ERROR (§6.4).
* PING: length 8, else FRAME_SIZE_ERROR; a nonzero stream is a PROTOCOL_ERROR (§6.7).
* GOAWAY: at least 8 octets (Last-Stream-ID and Error Code, §4.2, §6.8), a zero stream.
* WINDOW_UPDATE: length 4, else FRAME_SIZE_ERROR; a zero increment is a PROTOCOL_ERROR (§6.9).
* PRIORITY: stream 0 is a PROTOCOL_ERROR; length 5, else FRAME_SIZE_ERROR (§6.3).
* Every other type is accepted and ignored (§4.1). -/
def payloadUnchecked (strictPadding : Bool) (h : FrameHeader) (p : List UInt8) :
    Except ErrorCode Payload :=
  match h.type.toNat with
  | 0 | 1 | 5 => fieldPayload strictPadding h p
  | 9 => if h.stream = 0 then .error .protocolError else .ok (.fragment h.length)
  | 4 =>
    if h.stream ≠ 0 then .error .protocolError
    else if hasFlag h.flags ackFlag then
      if h.length ≠ 0 then .error .frameSizeError else .ok (.settings true 0)
    else if h.length % 6 ≠ 0 then .error .frameSizeError
    else .ok (.settings false (h.length / 6))
  | 3 =>
    if h.length ≠ 4 then .error .frameSizeError
    else if h.stream = 0 then .error .protocolError else .ok .rstStream
  | 6 =>
    if h.length ≠ 8 then .error .frameSizeError
    else if h.stream ≠ 0 then .error .protocolError else .ok .ping
  | 7 =>
    if h.length < 8 then .error .frameSizeError
    else if h.stream ≠ 0 then .error .protocolError else .ok .goaway
  | 8 =>
    if h.length ≠ 4 then .error .frameSizeError
    else if windowIncrement p = 0 then .error .protocolError
    else .ok (.windowUpdate (windowIncrement p))
  | 2 =>
    if h.stream = 0 then .error .protocolError
    else if h.length ≠ 5 then .error .frameSizeError else .ok .priority
  | _ => .ok .other

/-- §4.1, §4.2 and §6.1-§6.9 for one complete frame: `none` unless `p` holds exactly the
`h.length` payload octets the header's Length field announces (§4.1), otherwise the accepted
contents or the error of `payloadUnchecked`. -/
def payload (strictPadding : Bool) (h : FrameHeader) (p : List UInt8) :
    Option (Except ErrorCode Payload) :=
  if p.length = h.length then some (payloadUnchecked strictPadding h p) else none

/-! ## Properties -/

/-- DATA, HEADERS and PUSH_PROMISE frames are read by `fieldPayload`. -/
theorem unchecked_eq_field (s : Bool) (h : FrameHeader) (p : List UInt8)
    (ht : h.type.toNat = 0 ∨ h.type.toNat = 1 ∨ h.type.toNat = 5) :
    payloadUnchecked s h p = fieldPayload s h p := by
  unfold payloadUnchecked; rcases ht with ht | ht | ht <;> simp [ht]

/-- §4.1: a frame of a type RFC 9113 does not define (above 9) is accepted and carries nothing. -/
theorem unchecked_unknown (s : Bool) (h : FrameHeader) (p : List UInt8) (ht : 9 < h.type.toNat) :
    payloadUnchecked s h p = .ok .other := by
  unfold payloadUnchecked; split <;> first | rfl | omega

/-- What an accepted DATA, HEADERS or PUSH_PROMISE payload satisfies: a nonzero stream, prefix
fields and padding that fit in the frame, zero padding under the strict reading, and contents
of the frame's type; a promised stream is a nonzero even 31-bit identifier (§6.6, §5.1.1). -/
theorem fieldPayload_ok (s : Bool) (h : FrameHeader) (p : List UInt8) (x : Payload)
    (hx : fieldPayload s h p = .ok x) :
    h.stream ≠ 0 ∧ prefixLen h + padLen h p ≤ h.length ∧
      (s = true → allZero (p.drop (h.length - padLen h p)) = true) ∧
      ((h.type.toNat = 0 ∧ x = .data (h.length - prefixLen h - padLen h p)) ∨
        (h.type.toNat = 1 ∧ x = .fragment (h.length - prefixLen h - padLen h p)) ∨
        (h.type.toNat ≠ 0 ∧ h.type.toNat ≠ 1 ∧ ∃ q, q ≠ 0 ∧ q % 2 = 0 ∧ q < 2 ^ 31 ∧
          x = .promise q (h.length - prefixLen h - padLen h p))) := by
  unfold fieldPayload at hx
  by_cases hs : h.stream = 0
  · simp [hs] at hx
  by_cases hl : h.length < prefixLen h
  · simp [hs, hl] at hx
  by_cases hp : padded h = true ∧ h.length ≤ padLen h p
  · simp [hs, hl, hp] at hx
  by_cases hq : h.length - prefixLen h < padLen h p
  · simp [hs, hl, hp, hq] at hx
  by_cases ha : (s && !allZero (p.drop (h.length - padLen h p))) = true
  · simp [hs, hl, hp, hq, ha] at hx
  have hz : (s && !allZero (p.drop (h.length - padLen h p))) = false := by simpa using ha
  refine ⟨hs, by omega, fun h1 => by subst h1; simpa using ha, ?_⟩
  simp only [hs, hl, hp, hq, hz, Bool.false_eq_true, ↓reduceIte] at hx
  split at hx
  · simp only [Except.ok.injEq] at hx; exact .inl ⟨by assumption, hx.symm⟩
  · simp only [Except.ok.injEq] at hx; exact .inr (.inl ⟨by assumption, hx.symm⟩)
  · split at hx
    · simp at hx
    · rename_i hn0 hn1 hq'
      refine .inr (.inr ⟨hn0, hn1, promisedStream h p, by omega, by omega, uint31_lt _ _ _ _, ?_⟩)
      simp only [Except.ok.injEq] at hx
      exact hx.symm

/-- DATA, HEADERS, PUSH_PROMISE, CONTINUATION, RST_STREAM and PRIORITY frames are accepted only
on a nonzero stream; SETTINGS, PING and GOAWAY only on stream 0. -/
theorem unchecked_ok_stream (s : Bool) (h : FrameHeader) (p : List UInt8) (x : Payload)
    (hx : payloadUnchecked s h p = .ok x) :
    ((h.type.toNat = 0 ∨ h.type.toNat = 1 ∨ h.type.toNat = 5 ∨ h.type.toNat = 9 ∨
        h.type.toNat = 3 ∨ h.type.toNat = 2) → h.stream ≠ 0) ∧
    ((h.type.toNat = 4 ∨ h.type.toNat = 6 ∨ h.type.toNat = 7) → h.stream = 0) := by
  unfold payloadUnchecked at hx
  split at hx
  all_goals first
    | exact ⟨fun _ => (fieldPayload_ok s h p x hx).1, by omega⟩
    | (constructor <;> intro ht <;> (try omega) <;> (repeat' split at hx) <;> simp_all)

/-- An accepted DATA, HEADERS or PUSH_PROMISE frame's data or fragment is the payload minus its
prefix fields and padding, so it fits in the frame. -/
theorem unchecked_len (s : Bool) (h : FrameHeader) (p : List UInt8) (n : Nat)
    (ht : h.type.toNat = 0 ∨ h.type.toNat = 1 ∨ h.type.toNat = 5)
    (hx : payloadUnchecked s h p = .ok (.data n) ∨ payloadUnchecked s h p = .ok (.fragment n) ∨
      ∃ q, payloadUnchecked s h p = .ok (.promise q n)) :
    n = h.length - prefixLen h - padLen h p ∧ n + prefixLen h + padLen h p ≤ h.length := by
  have hf : payloadUnchecked s h p = fieldPayload s h p := by
    unfold payloadUnchecked; rcases ht with ht | ht | ht <;> simp [ht]
  rw [hf] at hx
  rcases hx with hx | hx | ⟨q, hx⟩ <;>
    obtain ⟨-, hle, -, hc⟩ := fieldPayload_ok s h p _ hx <;>
    rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, -, _, -, -, -, hc⟩
  all_goals first
    | (simp only [Payload.data.injEq, Payload.fragment.injEq, Payload.promise.injEq] at hc; omega)
    | simp at hc

/-- An accepted PUSH_PROMISE promises a nonzero even 31-bit stream identifier (§6.6, §5.1.1). -/
theorem unchecked_promise (s : Bool) (h : FrameHeader) (p : List UInt8) (q n : Nat)
    (hx : payloadUnchecked s h p = .ok (.promise q n)) :
    h.type.toNat = 5 ∧ q ≠ 0 ∧ q % 2 = 0 ∧ q < 2 ^ 31 := by
  unfold payloadUnchecked at hx
  split at hx
  all_goals first
    | (obtain ⟨-, -, -, hc⟩ := fieldPayload_ok s h p _ hx
       rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨h0, h1, q', hq1, hq2, hq3, hc⟩ <;> simp at hc
       obtain ⟨rfl, -⟩ := hc; exact ⟨by omega, hq1, hq2, hq3⟩)
    | ((repeat' split at hx) <;> simp at hx)

/-- An accepted WINDOW_UPDATE has length 4 and an increment in `1 .. 2^31 - 1` (§6.9). -/
theorem unchecked_windowUpdate (s : Bool) (h : FrameHeader) (p : List UInt8) (i : Nat)
    (hx : payloadUnchecked s h p = .ok (.windowUpdate i)) :
    h.type = windowUpdateType ∧ h.length = 4 ∧ i = windowIncrement p ∧ 0 < i ∧ i < 2 ^ 31 := by
  unfold payloadUnchecked at hx
  split at hx
  all_goals first
    | (obtain ⟨-, -, -, hc⟩ := fieldPayload_ok s h p _ hx
       rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, -, q', -, -, -, hc⟩ <;> simp at hc)
    | ((repeat' split at hx) <;> simp at hx <;> try (
        rename_i ht _ _
        subst hx
        exact ⟨UInt8.toNat_inj.mp (by rw [ht]; rfl), by omega, rfl, by omega, uint31_lt _ _ _ _⟩))

/-- A SETTINGS frame without ACK is accepted exactly when it is on stream 0 and its length is a
multiple of 6, and then carries `length / 6` parameters (§6.5). -/
theorem unchecked_settings (s : Bool) (h : FrameHeader) (p : List UInt8) (ht : h.type = SETTINGS)
    (hack : hasFlag h.flags ackFlag = false) (c : Nat) :
    payloadUnchecked s h p = .ok (.settings false c) ↔ h.stream = 0 ∧ h.length % 6 = 0 ∧ c = h.length / 6 := by
  have : h.type.toNat = 4 := by rw [ht]; rfl
  simp only [payloadUnchecked, this, hack]
  by_cases h0 : h.stream = 0 <;> by_cases h6 : h.length % 6 = 0 <;> simp [h0, h6] <;> omega

/-- A SETTINGS frame with ACK is accepted exactly when it is empty and on stream 0 (§6.5). -/
theorem unchecked_settings_ack (s : Bool) (h : FrameHeader) (p : List UInt8) (ht : h.type = SETTINGS)
    (hack : hasFlag h.flags ackFlag = true) :
    (∃ x, payloadUnchecked s h p = .ok x) ↔ h.stream = 0 ∧ h.length = 0 := by
  have : h.type.toNat = 4 := by rw [ht]; rfl
  simp only [payloadUnchecked, this, hack]
  by_cases h0 : h.stream = 0 <;> by_cases hl : h.length = 0 <;> simp [h0, hl]

/-- §6.1: a PADDED DATA frame whose padding is as long as its payload, or longer, is rejected. -/
theorem unchecked_data_padding (s : Bool) (h : FrameHeader) (p : List UInt8) (ht : h.type = DATA)
    (hp : hasFlag h.flags PADDED = true) (hpad : h.length ≤ (p.headD 0).toNat) (x : Payload) :
    payloadUnchecked s h p ≠ .ok x := by
  intro hx
  have h0 : h.type.toNat = 0 := by rw [ht]; rfl
  have hpd : padded h = true := by simp [padded, hp, ht]
  have hpl : padLen h p = (p.headD 0).toNat := by simp [padLen, hpd]
  have hpre : 1 ≤ prefixLen h := by
    unfold prefixLen; simp only [hpd, ↓reduceIte]
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  rw [unchecked_eq_field s h p (.inl h0)] at hx
  have := (fieldPayload_ok s h p x hx).2.1
  omega

/-- Checking padding is optional (§6.1): every frame the strict reading accepts is accepted, with
the same contents, by the lenient one. -/
theorem unchecked_strict_lenient (h : FrameHeader) (p : List UInt8) (x : Payload)
    (hx : payloadUnchecked true h p = .ok x) : payloadUnchecked false h p = .ok x := by
  have hf : fieldPayload true h p = .ok x → fieldPayload false h p = .ok x := by
    intro hx
    have hz := (fieldPayload_ok true h p x hx).2.2.1 rfl
    unfold fieldPayload at hx ⊢
    simpa [hz] using hx
  unfold payloadUnchecked at hx ⊢
  split <;> simp_all

/-! ### The checked reading -/

/-- `payload` answers exactly for a payload of the announced length. -/
theorem payload_eq_some (s : Bool) (h : FrameHeader) (p : List UInt8)
    (r : Except ErrorCode Payload) :
    payload s h p = some r ↔ p.length = h.length ∧ payloadUnchecked s h p = r := by
  unfold payload
  by_cases hl : p.length = h.length <;> simp [hl]

/-- A payload whose length differs from the header's Length field gets no answer. -/
theorem payload_eq_none (s : Bool) (h : FrameHeader) (p : List UInt8) :
    payload s h p = none ↔ p.length ≠ h.length := by
  unfold payload
  by_cases hl : p.length = h.length <;> simp [hl]

/-- §4.1: a frame of a type RFC 9113 does not define (above 9) is accepted and carries
nothing. -/
theorem payload_unknown (s : Bool) (h : FrameHeader) (p : List UInt8) (hl : p.length = h.length)
    (ht : 9 < h.type.toNat) : payload s h p = some (.ok .other) :=
  (payload_eq_some s h p _).mpr ⟨hl, unchecked_unknown s h p ht⟩

/-- DATA, HEADERS, PUSH_PROMISE, CONTINUATION, RST_STREAM and PRIORITY frames are accepted only
on a nonzero stream; SETTINGS, PING and GOAWAY only on stream 0. -/
theorem payload_ok_stream (s : Bool) (h : FrameHeader) (p : List UInt8) (x : Payload)
    (hx : payload s h p = some (.ok x)) :
    ((h.type.toNat = 0 ∨ h.type.toNat = 1 ∨ h.type.toNat = 5 ∨ h.type.toNat = 9 ∨
        h.type.toNat = 3 ∨ h.type.toNat = 2) → h.stream ≠ 0) ∧
    ((h.type.toNat = 4 ∨ h.type.toNat = 6 ∨ h.type.toNat = 7) → h.stream = 0) :=
  unchecked_ok_stream s h p x ((payload_eq_some s h p _).mp hx).2

/-- An accepted DATA, HEADERS or PUSH_PROMISE frame's data or fragment is the payload minus its
prefix fields and padding, so it fits in the frame. -/
theorem payload_len (s : Bool) (h : FrameHeader) (p : List UInt8) (n : Nat)
    (ht : h.type.toNat = 0 ∨ h.type.toNat = 1 ∨ h.type.toNat = 5)
    (hx : payload s h p = some (.ok (.data n)) ∨ payload s h p = some (.ok (.fragment n)) ∨
      ∃ q, payload s h p = some (.ok (.promise q n))) :
    n = h.length - prefixLen h - padLen h p ∧ n + prefixLen h + padLen h p ≤ h.length := by
  apply unchecked_len s h p n ht
  rcases hx with hx | hx | ⟨q, hx⟩
  · exact .inl ((payload_eq_some s h p _).mp hx).2
  · exact .inr (.inl ((payload_eq_some s h p _).mp hx).2)
  · exact .inr (.inr ⟨q, ((payload_eq_some s h p _).mp hx).2⟩)

/-- An accepted PUSH_PROMISE promises a nonzero even 31-bit stream identifier (§6.6, §5.1.1). -/
theorem payload_promise (s : Bool) (h : FrameHeader) (p : List UInt8) (q n : Nat)
    (hx : payload s h p = some (.ok (.promise q n))) :
    h.type.toNat = 5 ∧ q ≠ 0 ∧ q % 2 = 0 ∧ q < 2 ^ 31 :=
  unchecked_promise s h p q n ((payload_eq_some s h p _).mp hx).2

/-- An accepted WINDOW_UPDATE has length 4 and an increment in `1 .. 2^31 - 1` (§6.9). -/
theorem payload_windowUpdate (s : Bool) (h : FrameHeader) (p : List UInt8) (i : Nat)
    (hx : payload s h p = some (.ok (.windowUpdate i))) :
    h.type = windowUpdateType ∧ h.length = 4 ∧ i = windowIncrement p ∧ 0 < i ∧ i < 2 ^ 31 :=
  unchecked_windowUpdate s h p i ((payload_eq_some s h p _).mp hx).2

/-- A complete SETTINGS frame without ACK is accepted exactly when it is on stream 0 and its
length is a multiple of 6, and then carries `length / 6` parameters (§6.5). -/
theorem payload_settings (s : Bool) (h : FrameHeader) (p : List UInt8) (hl : p.length = h.length)
    (ht : h.type = SETTINGS) (hack : hasFlag h.flags ackFlag = false) (c : Nat) :
    payload s h p = some (.ok (.settings false c)) ↔
      h.stream = 0 ∧ h.length % 6 = 0 ∧ c = h.length / 6 := by
  rw [payload_eq_some, ← unchecked_settings s h p ht hack c]
  exact ⟨fun h => h.2, fun h' => ⟨hl, h'⟩⟩

/-- A complete SETTINGS frame with ACK is accepted exactly when it is empty and on stream 0
(§6.5). -/
theorem payload_settings_ack (s : Bool) (h : FrameHeader) (p : List UInt8)
    (hl : p.length = h.length) (ht : h.type = SETTINGS) (hack : hasFlag h.flags ackFlag = true) :
    (∃ x, payload s h p = some (.ok x)) ↔ h.stream = 0 ∧ h.length = 0 := by
  rw [← unchecked_settings_ack s h p ht hack]
  simp only [payload_eq_some, hl, true_and]

/-- §6.1: a PADDED DATA frame whose padding is as long as its payload, or longer, is rejected. -/
theorem payload_data_padding (s : Bool) (h : FrameHeader) (p : List UInt8) (ht : h.type = DATA)
    (hp : hasFlag h.flags PADDED = true) (hpad : h.length ≤ (p.headD 0).toNat) (x : Payload) :
    payload s h p ≠ some (.ok x) := fun hx =>
  unchecked_data_padding s h p ht hp hpad x ((payload_eq_some s h p _).mp hx).2

/-- Checking padding is optional (§6.1): every frame the strict reading accepts is accepted, with
the same contents, by the lenient one. -/
theorem payload_strict_lenient (h : FrameHeader) (p : List UInt8) (x : Payload)
    (hx : payload true h p = some (.ok x)) : payload false h p = some (.ok x) := by
  obtain ⟨hl, hx⟩ := (payload_eq_some true h p _).mp hx
  exact (payload_eq_some false h p _).mpr ⟨hl, unchecked_strict_lenient h p x hx⟩

/-- §6.5.2: SETTINGS_INITIAL_WINDOW_SIZE and SETTINGS_MAX_FRAME_SIZE are rejected exactly
outside the ranges of `initialWindowValid` and `maxFrameSizeValid`; a server accepts
SETTINGS_ENABLE_PUSH exactly when it is 0 or 1, and a client exactly when it is 0. -/
theorem settingError_spec (client : Bool) (v : Nat) :
    (settingError client 4 v = none ↔ initialWindowValid v = true) ∧
    (settingError client 5 v = none ↔ maxFrameSizeValid v = true) ∧
    (settingError false 2 v = none ↔ v ≤ 1) ∧
    (settingError true 2 v = none ↔ v = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [settingError] <;> (repeat' split) <;> simp_all <;> omega

/-- Unknown setting identifiers are ignored (§6.5.2). -/
theorem settingError_unknown (client : Bool) (id v : Nat) (h : id ≠ 2 ∧ id ≠ 4 ∧ id ≠ 5) :
    settingError client id v = none := by
  simp [settingError, h.1, h.2.1, h.2.2]

end Spec

end ProxygenH2
