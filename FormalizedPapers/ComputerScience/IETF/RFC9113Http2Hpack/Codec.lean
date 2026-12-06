/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/HTTP2Codec.cpp` and `proxygen/lib/http/session/HTTPSession.cpp` from Proxygen (https://github.com/meta/proxygen), commit `d195bf2e25f7149e9b63a549a395013b1abe180c`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Frame

/-!
# Frame sequencing in `HTTP2Codec` (RFC 9113 §4.2, §4.3, §6.1, §6.2, §6.10)

`Spec.sequence` is the field-block contiguity rule: while a block is open only CONTINUATION
frames on its stream may follow, CONTINUATION frames appear only inside a block, and DATA and
field-block frames need a nonzero stream. `Model` transcribes the ingress side of a downstream
(server) `HTTP2Codec`: `onIngress`, the `parseFrame` preamble, the DATA paths and the
field-block bookkeeping, plus `HTTPSession::processReadData`, which presents unparsed octets
again with the next read. Field-block decoding (`Block.lean`), `checkNewStream`'s stream-ID
monotonicity, the validators of the other frame types and the session callbacks are not
modeled: decoding is taken to succeed, other frame types are accepted, and only `onBody` and
`onHeadersComplete` are recorded.
-/

set_option autoImplicit false

namespace ProxygenH2

/-- Frame type `DATA` (0). These frame types and flags are Proxygen's (HTTP2Framer.h:34-55). -/
def DATA : UInt8 := 0
/-- Frame type `HEADERS` (1). -/
def HEADERS : UInt8 := 1
/-- Frame type `SETTINGS` (4). -/
def SETTINGS : UInt8 := 4
/-- Frame type `PUSH_PROMISE` (5). -/
def pushPromise : UInt8 := 5
/-- Frame type `CONTINUATION` (9). -/
def CONTINUATION : UInt8 := 9
/-- Flag `END_HEADERS` (0x4): the frame ends its field block. -/
def endHeaders : UInt8 := 0x4
/-- Flag `PADDED` (0x8): the payload starts with a Pad Length octet. -/
def PADDED : UInt8 := 0x8
/-- Flag `PRIORITY` (0x20): a HEADERS payload carries 5 octets of priority fields. -/
def PRIORITY : UInt8 := 0x20

/-- §4.3: frames carrying a field block fragment (`frameAffectsCompression`, HTTP2Framer.cpp:235-238). -/
def carriesFieldBlock (t : UInt8) : Bool :=
  decide (t = HEADERS) || decide (t = pushPromise) || decide (t = CONTINUATION)

namespace Spec

/-- §4.3, §6.1, §6.2, §6.6, §6.10: given the stream of the open field block, if any, the
block state after frame `h`; `none` is a connection error of type PROTOCOL_ERROR. -/
def sequence (opened : Option Nat) (h : FrameHeader) : Option (Option Nat) :=
  match opened with
  | some s =>
    if h.type = CONTINUATION ∧ h.stream = s then
      some (if h.flags &&& endHeaders = 0 then some s else none)
    else none
  | none =>
    if h.type = CONTINUATION then none
    else if (carriesFieldBlock h.type || decide (h.type = DATA)) ∧ h.stream = 0 then none
    else if carriesFieldBlock h.type ∧ h.flags &&& endHeaders = 0 then some (some h.stream)
    else some none

end Spec

namespace Model

/-- `FrameState` (HTTP2Codec.h:307-313). -/
inductive FrameState where
  | upstreamPreface
  | expectFirstSettings
  | frameHeader
  | frameData
  | dataFrameData
  deriving DecidableEq, Repr

/-- The callbacks recorded: `onBody(stream, length)` and `onHeadersComplete(stream)`. -/
inductive Event where
  | body (stream : UInt32) (len : Nat)
  | headersComplete (stream : UInt32)
  deriving DecidableEq, Repr

/-- Ingress state of a downstream `HTTP2Codec` (HTTP2Codec.h:280-337). `blockLen` is
`curHeaderBlock_.chainLength()`; the two limits are the egress SETTINGS values. -/
structure Codec where
  /-- The parser state. -/
  state : FrameState
  /-- The header of the frame being parsed. -/
  hdr : Header32
  /-- The stream whose CONTINUATION must come next, or 0 when no field block is open. -/
  expectedCont : UInt64
  /-- How many more CONTINUATION frames the open field block may have. -/
  contLeft : UInt8
  /-- Octets of the open field block received so far. -/
  blockLen : Nat
  /-- Payload octets of the current DATA frame not yet parsed. -/
  pendingData : Nat
  /-- Padding octets of the current DATA frame not yet skipped. -/
  pendingPad : Nat
  /-- The advertised SETTINGS_MAX_FRAME_SIZE; a longer frame payload is a FRAME_SIZE_ERROR. -/
  maxRecvFrameSize : UInt32
  /-- The advertised SETTINGS_MAX_HEADER_LIST_SIZE; field block frames whose lengths add up past
  it are a PROTOCOL_ERROR. -/
  maxHeaderList : UInt32
  /-- The callbacks delivered so far, oldest first. -/
  events : List Event
  deriving DecidableEq, Repr

/-- `kMaxContinuationFramesPerHeaderBlock` (HTTP2Codec.h:335). -/
def maxContinuations : UInt8 := 100

/-- The checks at the top of `parseFrame` (HTTP2Codec.cpp:170-225). -/
def preamble (c : Codec) : Except ErrorCode Codec :=
  let h := c.hdr
  if c.expectedCont ≠ 0 ∧ (h.type ≠ CONTINUATION ∨ c.expectedCont ≠ h.stream.toUInt64) then
    .error .protocolError
  else if c.expectedCont = 0 ∧ h.type = CONTINUATION then .error .protocolError
  else if carriesFieldBlock h.type ∧ c.blockLen + h.length.toNat > c.maxHeaderList.toNat then
    .error .protocolError
  else if h.type = CONTINUATION ∧ c.contLeft = 0 then .error .enhanceYourCalm
  else .ok { c with
    contLeft := if h.type = CONTINUATION then c.contLeft - 1 else maxContinuations,
    expectedCont :=
      if carriesFieldBlock h.type ∧ h.flags &&& endHeaders = 0 then h.stream.toUInt64 else 0 }

/-- `parsePadding` (HTTP2Framer.cpp:182-205): the pad length and the octets left to parse. -/
def parsePadding (h : Header32) (payload : List UInt8) : Except ErrorCode (Nat × Nat) :=
  if h.flags &&& PADDED ≠ 0 then
    if h.length.toNat < 1 then .error .frameSizeError
    else if h.length.toNat - 1 < (payload.headD 0).toNat then .error .protocolError
    else .ok ((payload.headD 0).toNat, h.length.toNat - 1 - (payload.headD 0).toNat)
  else .ok (0, h.length.toNat)

/-- Octets of the Pad Length field, if present. -/
def padField (h : Header32) : Nat := if h.flags &&& PADDED ≠ 0 then 1 else 0

/-- `parseAllData` with `http2::parseData` and strict `skipPadding` (HTTP2Codec.cpp:289-308,
HTTP2Framer.cpp:207-222, 260-278). -/
def parseAllData (c : Codec) (payload : List UInt8) : Codec × ErrorCode :=
  if c.hdr.stream = 0 then (c, .protocolError)
  else match parsePadding c.hdr payload with
    | .error e => (c, e)
    | .ok (pad, n) =>
      if ((payload.drop (padField c.hdr + n)).take pad).any (· ≠ 0) then (c, .protocolError)
      else if pad + padField c.hdr > 0 ∨ n > 0 then
        ({ c with events := c.events ++ [.body c.hdr.stream n] }, .noError)
      else (c, .noError)

/-- `parseHeadersImpl` (HTTP2Codec.cpp:418-527): append the fragment; at END_HEADERS the block
is decoded and validated, both assumed to succeed, `onHeadersComplete` fires (519-522) and the
buffer is released. A decoding error would be a connection COMPRESSION_ERROR (lines 550-578);
a validation failure, a stream error delivered instead of `onHeadersComplete` (493-496). -/
def fieldBlock (c : Codec) (fragment : Nat) : Codec × ErrorCode :=
  if c.hdr.flags &&& endHeaders ≠ 0 then
    ({ c with blockLen := 0, events := c.events ++ [.headersComplete c.hdr.stream] }, .noError)
  else ({ c with blockLen := c.blockLen + fragment }, .noError)

/-- `parseHeaders` (HTTP2Codec.cpp:392-406, HTTP2Framer.cpp:302-322) with the initiator check of
`checkNewStream` (lines 986-993): a downstream codec rejects even streams. -/
def parseHeadersFrame (c : Codec) (payload : List UInt8) : Codec × ErrorCode :=
  if c.hdr.stream = 0 then (c, .protocolError)
  else match parsePadding c.hdr payload with
    | .error e => (c, e)
    | .ok (pad, n) =>
      let prio := if c.hdr.flags &&& PRIORITY ≠ 0 then 5 else 0
      if n < prio then (c, .frameSizeError)
      else if ((payload.drop (padField c.hdr + n)).take pad).any (· ≠ 0) then (c, .protocolError)
      else if c.hdr.stream % 2 = 0 then (c, .protocolError)
      else fieldBlock c (n - prio)

/-- `parseFrame`'s dispatch (HTTP2Codec.cpp:227-265); PUSH_PROMISE always fails downstream
(lines 862-865). -/
def dispatch (c : Codec) (payload : List UInt8) : Codec × ErrorCode :=
  if c.hdr.type = DATA then parseAllData c payload
  else if c.hdr.type = HEADERS then parseHeadersFrame c payload
  else if c.hdr.type = pushPromise then (c, .protocolError)
  else if c.hdr.type = CONTINUATION then
    if c.hdr.stream = 0 then (c, .protocolError) else fieldBlock c c.hdr.length.toNat
  else (c, .noError)

/-- `parseFrame` (HTTP2Codec.cpp:166-266). -/
def parseFrame (c : Codec) (payload : List UInt8) : Codec × ErrorCode :=
  match preamble c with
  | .error e => (c, e)
  | .ok c => dispatch c payload

/-- `parseDataFrameData` (HTTP2Codec.cpp:310-390), for a DATA frame whose payload is not yet
complete. It reads only `curHeader_` and the two pending counters, never
`expectedContinuationStream_`. It returns the new counters, the `onBody` length if one is
delivered, the octets consumed and the error. -/
def parseDataFrameData (hdr : Header32) (pendingData pendingPad : Nat) (buf : List UInt8) :
    (Nat × Nat × Option Nat) × Nat × ErrorCode :=
  if buf = [] then ((pendingData, pendingPad, none), 0, .noError)
  else if pendingData = hdr.length.toNat ∧ pendingPad = 0 ∧ hdr.flags &&& PADDED ≠ 0 ∧
      buf.length = 1 then ((pendingData, pendingPad, none), 0, .noError)
  else
    let first := pendingData = hdr.length.toNat ∧ pendingPad = 0
    match (if first then parsePadding hdr buf else .ok (0, 0)) with
    | .error e => ((pendingData, pendingPad, none), 0, e)
    | .ok (pad, _) =>
      let padding := if first then pad + padField hdr else 0
      let pp1 := if padding > 0 then padding - 1 else pendingPad
      let pd1 := if padding > 0 then pendingData - 1 else pendingData
      let buf1 := if padding > 0 then buf.drop 1 else buf
      let used1 := if padding > 0 then 1 else 0
      let toClone := if buf1 ≠ [] ∧ pd1 > pp1 then min (pd1 - pp1) buf1.length else 0
      let buf2 := buf1.drop toClone
      let toSkip := if buf2 ≠ [] ∧ pp1 > 0 then min pp1 buf2.length else 0
      if (buf2.take toSkip).any (· ≠ 0) then ((pd1 - toClone, pp1, none), used1 + toClone, .protocolError)
      else ((pd1 - toClone - toSkip, pp1 - toSkip,
          if padding > 0 ∨ toClone > 0 then some toClone else none),
        used1 + toClone + toSkip, .noError)

/-- The 24-octet client connection preface (HTTP2Constants.cpp:37). -/
def connectionPreface : List UInt8 := (String.toUTF8 "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n").data.toList

private def rank : FrameState → Nat
  | .frameData | .dataFrameData => 1
  | _ => 0

/-- The `while` loop of `onIngress` (HTTP2Codec.cpp:63-164) over the unparsed octets `buf`;
returns the state, the octets parsed and the connection error. -/
def ingress (c : Codec) (buf : List UInt8) (parsed : Nat) : Codec × Nat × ErrorCode :=
  if hp : c.state = .upstreamPreface then
    if h24 : 24 ≤ buf.length then
      if buf.take 24 ≠ connectionPreface then
        ({ c with state := .expectFirstSettings }, parsed + 24, .protocolError)
      else ingress { c with state := .expectFirstSettings } (buf.drop 24) (parsed + 24)
    else (c, parsed, .noError)
  else if _hh : c.state = .frameHeader ∨ c.state = .expectFirstSettings then
    match _hb : buf with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest =>
      let h := parseFrameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8
      let err : ErrorCode :=
        if h.length > c.maxRecvFrameSize then .frameSizeError
        else if c.state = .expectFirstSettings ∧ h.type ≠ SETTINGS then .protocolError
        else .noError
      let c' := { c with
        hdr := h
        state := if h.type = DATA then .dataFrameData else .frameData
        pendingData := if h.type = DATA then h.length.toNat else c.pendingData
        pendingPad := if h.type = DATA then 0 else c.pendingPad }
      if err ≠ .noError then (c', parsed + 9, err) else ingress c' rest (parsed + 9)
    | _ => (c, parsed, .noError)
  else if _hd : c.state = .dataFrameData ∧ 0 < buf.length ∧
      (buf.length < c.hdr.length.toNat ∨ c.pendingData < c.hdr.length.toNat) then
    match parseDataFrameData c.hdr c.pendingData c.pendingPad buf with
    | ((pd, pp, body), n, err) =>
      let c' := { c with pendingData := pd, pendingPad := pp,
                         events := c.events ++ (body.map (Event.body c.hdr.stream)).toList }
      if n = 0 ∧ c'.pendingData > 0 then (c', parsed, err)
      else
        let c'' := if c'.pendingData = 0 then { c' with state := .frameHeader } else c'
        if _hn : err ≠ .noError ∨ n = 0 ∨ buf.length < n then (c'', parsed + n, err)
        else ingress c'' (buf.drop n) (parsed + n)
  else if _hl : c.hdr.length.toNat ≤ buf.length then
    match parseFrame c (buf.take c.hdr.length.toNat) with
    | (c', err) =>
      if err ≠ .noError then ({ c' with state := .frameHeader }, parsed + c.hdr.length.toNat, err)
      else ingress { c' with state := .frameHeader } (buf.drop c.hdr.length.toNat)
        (parsed + c.hdr.length.toNat)
  else (c, parsed, .noError)
termination_by 2 * buf.length + min 1 (rank c.state)
decreasing_by
  · simp only [List.length_drop]; omega
  · simp only [List.length_cons]; omega
  · simp only [List.length_drop]; omega
  · have h1 : rank c.state = 1 := by cases hc : c.state <;> simp_all [rank]
    have h0 : rank FrameState.frameHeader = 0 := rfl
    simp only [List.length_drop, h1, h0]; omega

/-- `HTTP2Codec::onIngress(buf)`: octets parsed and the connection error (reported through
`checkConnectionError`, line 162). -/
def onIngress (c : Codec) (buf : List UInt8) : Codec × Nat × ErrorCode := ingress c buf 0

/-- `HTTPSession::processReadData` (HTTPSession.cpp:497-519): parse until no progress or a
connection error, keeping the unparsed octets for the next read. -/
def processReadData (c : Codec) (buf : List UInt8) : Codec × List UInt8 × ErrorCode :=
  if _hb : buf = [] then (c, [], .noError)
  else match onIngress c buf with
    | (c', n, err) =>
      if err ≠ .noError then (c', buf.drop n, err)
      else if _hn : n = 0 then (c', buf, .noError)
      else processReadData c' (buf.drop n)
termination_by buf.length
decreasing_by
  have := List.length_pos_iff.mpr _hb; simp only [List.length_drop]; omega

/-- A sequence of socket reads, each appended to the octets left unparsed. -/
def feed (c : Codec) (leftover : List UInt8) : List (List UInt8) → Codec × List UInt8 × ErrorCode
  | [] => (c, leftover, .noError)
  | chunk :: chunks =>
    match processReadData c (leftover ++ chunk) with
    | (c', rest, err) => if err ≠ .noError then (c', rest, err) else feed c' rest chunks

end Model

/-- Proxygen's `uint32_t` frame header as §4.1 fields. -/
def Model.Header32.toSpec (h : Model.Header32) : FrameHeader := ⟨h.length.toNat, h.type, h.flags, h.stream.toNat⟩

/-- `expectedContinuationStream_` encodes "no open block" as 0. -/
def encodeOpen : Option Nat → UInt64
  | none => 0
  | some s => UInt64.ofNat s

private theorem dispatch_expectedCont (c : Model.Codec) (p : List UInt8) :
    (Model.dispatch c p).1.expectedCont = c.expectedCont := by
  unfold Model.dispatch Model.parseAllData Model.parseHeadersFrame Model.fieldBlock
  repeat (first | rfl | split | dsimp only)

private theorem preamble_error (c : Model.Codec) (e : ErrorCode) (h : Model.preamble c = .error e) :
    e ≠ .noError := by
  unfold Model.preamble at h
  dsimp only at h
  split at h; · cases h; decide
  split at h; · cases h; decide
  split at h; · cases h; decide
  split at h; · cases h; decide
  cases h

private theorem dispatch_ok (c : Model.Codec) (p : List UInt8) (h : (Model.dispatch c p).2 = .noError) :
    c.hdr.type ≠ pushPromise ∧
      ((carriesFieldBlock c.hdr.type || decide (c.hdr.type = DATA)) → c.hdr.stream ≠ 0) := by
  unfold Model.dispatch at h
  by_cases hd : c.hdr.type = DATA
  · rw [ite_eq_left hd] at h
    unfold Model.parseAllData at h
    refine ⟨by rw [hd]; decide, fun _ => ?_⟩
    intro h0; rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right hd] at h
  by_cases hh : c.hdr.type = HEADERS
  · rw [ite_eq_left hh] at h
    unfold Model.parseHeadersFrame at h
    refine ⟨by rw [hh]; decide, fun _ => ?_⟩
    intro h0; rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right hh] at h
  by_cases hp : c.hdr.type = pushPromise
  · rw [ite_eq_left hp] at h; cases h
  rw [ite_eq_right hp] at h
  refine ⟨hp, fun hc => ?_⟩
  by_cases hk : c.hdr.type = CONTINUATION
  · rw [ite_eq_left hk] at h; intro h0; rw [ite_eq_left h0] at h; cases h
  · exfalso; simp [carriesFieldBlock, hd, hh, hp, hk] at hc

/-- Whole-frame soundness: every frame Proxygen's `parseFrame` accepts is allowed by the §4.3
contiguity rule, and `expectedContinuationStream_` tracks the open block. -/
theorem parseFrame_sequence (c : Model.Codec) (opened : Option Nat) (payload : List UInt8)
    (hopen : c.expectedCont = encodeOpen opened) (hs : c.hdr.stream.toNat < 2 ^ 31)
    (hpos : ∀ s, opened = some s → 0 < s ∧ s < 2 ^ 31)
    (h : (Model.parseFrame c payload).2 = .noError) :
    ∃ o', Spec.sequence opened c.hdr.toSpec = some o' ∧
      (Model.parseFrame c payload).1.expectedCont = encodeOpen o' := by
  unfold Model.parseFrame at h ⊢
  cases hp : Model.preamble c with
  | error e => rw [hp] at h; exact absurd h (preamble_error c e hp)
  | ok c' =>
    rw [hp] at h; dsimp only at h ⊢
    obtain ⟨hpp, hst⟩ := dispatch_ok c' payload h
    rw [dispatch_expectedCont]
    unfold Model.preamble at hp
    dsimp only at hp
    split at hp; · cases hp
    rename_i h1
    split at hp; · cases hp
    rename_i h2
    split at hp; · cases hp
    split at hp; · cases hp
    simp only [Except.ok.injEq] at hp
    subst hp
    dsimp only at hpp hst ⊢
    have hstream : UInt64.ofNat c.hdr.stream.toNat = c.hdr.stream.toUInt64 := by
      apply UInt64.toNat_inj.mp; simp
    cases opened with
    | some s =>
      obtain ⟨hs0, hs1⟩ := hpos s rfl
      have hne : c.expectedCont ≠ 0 := by
        rw [hopen]; intro h0; have := congrArg UInt64.toNat h0
        simp [encodeOpen, UInt64.toNat_ofNat'] at this; omega
      have h1' : ¬ (c.hdr.type ≠ CONTINUATION ∨ c.expectedCont ≠ c.hdr.stream.toUInt64) :=
        fun ho => h1 ⟨hne, ho⟩
      have hk : c.hdr.type = CONTINUATION := Decidable.not_not.mp (fun hk => h1' (Or.inl hk))
      have hseq : c.expectedCont = c.hdr.stream.toUInt64 :=
        Decidable.not_not.mp (fun he => h1' (Or.inr he))
      have hss : c.hdr.stream.toNat = s := by
        rw [hopen] at hseq; have := congrArg UInt64.toNat hseq
        simp [encodeOpen, UInt64.toNat_ofNat'] at this; omega
      have hc : carriesFieldBlock c.hdr.type = true := by rw [hk]; decide
      refine ⟨if c.hdr.flags &&& endHeaders = 0 then some s else none, ?_, ?_⟩
      · dsimp only [Spec.sequence, Model.Header32.toSpec]
        rw [ite_eq_left (show c.hdr.type = CONTINUATION ∧ c.hdr.stream.toNat = s from ⟨hk, hss⟩)]
      · by_cases he : c.hdr.flags &&& endHeaders = 0
        · rw [ite_eq_left (show carriesFieldBlock c.hdr.type = true ∧ c.hdr.flags &&& endHeaders = 0 from ⟨hc, he⟩),
            ite_eq_left he]
          simp only [encodeOpen]; rw [← hss, hstream]
        · rw [ite_eq_right (show ¬ (carriesFieldBlock c.hdr.type = true ∧ c.hdr.flags &&& endHeaders = 0)
            from fun h' => he h'.2), ite_eq_right he]; rfl
    | none =>
      have h0 : c.expectedCont = 0 := by rw [hopen]; rfl
      have hk : c.hdr.type ≠ CONTINUATION := fun hk => h2 ⟨h0, hk⟩
      dsimp only [Spec.sequence, Model.Header32.toSpec]
      rw [ite_eq_right hk]
      have hz0 : ¬ ((carriesFieldBlock c.hdr.type || decide (c.hdr.type = DATA)) = true ∧
          c.hdr.stream.toNat = 0) := by
        rintro ⟨hz, h'⟩; exact hst hz (UInt32.toNat_inj.mp (by simpa using h'))
      rw [ite_eq_right hz0]
      by_cases hb : carriesFieldBlock c.hdr.type = true ∧ c.hdr.flags &&& endHeaders = 0
      · rw [ite_eq_left hb, ite_eq_left hb]
        exact ⟨_, rfl, by simp only [encodeOpen]; exact hstream.symm⟩
      · rw [ite_eq_right hb, ite_eq_right hb]
        exact ⟨none, rfl, rfl⟩

/-- CONTINUATION flood checks for one frame (HTTP2Codec.cpp:189-221): a field-block frame is
buffered only within MAX_HEADER_LIST_SIZE, each CONTINUATION spends one unit of a budget, and
every other frame resets the budget to 100. A block therefore admits at most 100 CONTINUATION
frames after the frame that opens it; that trace-level consequence is not stated here. -/
theorem preamble_bounds (c c' : Model.Codec) (h : Model.preamble c = .ok c') :
    (carriesFieldBlock c.hdr.type = true → c.blockLen + c.hdr.length.toNat ≤ c.maxHeaderList.toNat) ∧
    (c.hdr.type = CONTINUATION → c'.contLeft.toNat + 1 = c.contLeft.toNat) ∧
    (c.hdr.type ≠ CONTINUATION → c'.contLeft = Model.maxContinuations) := by
  unfold Model.preamble at h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  simp only [Except.ok.injEq] at h; subst h
  refine ⟨fun hc => Decidable.not_not.mp (fun hn => h3 ⟨hc, by omega⟩), fun hk => ?_,
    fun hk => by simp [hk]⟩
  have hc0 : c.contLeft ≠ 0 := fun h0 => h4 ⟨hk, h0⟩
  simp only [hk, ite_true]
  have : 0 < c.contLeft.toNat := by
    rcases Nat.eq_zero_or_pos c.contLeft.toNat with h0 | h0
    · exact absurd (UInt8.toNat_inj.mp (by simpa using h0)) hc0
    · exact h0
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- §4.2: in the frame-header state, a frame longer than the advertised maximum is a
FRAME_SIZE_ERROR before any payload is read. -/
theorem oversized_rejected (c : Model.Codec) (hs : c.state = .frameHeader)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt8) (rest : List UInt8) (parsed : Nat)
    (h : (Model.parseFrameHeader b0 b1 b2 b3 b4 b5 b6 b7 b8).length > c.maxRecvFrameSize) :
    (Model.ingress c (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest) parsed).2.2 =
      .frameSizeError := by
  rw [Model.ingress]
  simp only [hs, reduceCtorEq, true_or, dite_true]
  simp [h]

end ProxygenH2
