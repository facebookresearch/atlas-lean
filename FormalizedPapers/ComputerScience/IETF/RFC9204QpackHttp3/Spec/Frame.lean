/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Varint

/-!
# HTTP/3 frame admission and SETTINGS (RFC 9114 §4.4, §6.2.1, §7.2, §9; RFC 9297 §2.1.1)

Which frame types a receiver processes, ignores or rejects on a control or request stream, and
how it reads and checks a SETTINGS payload.
-/

set_option autoImplicit false

namespace ProxygenH3

/-- RFC 9114 §8.1 and RFC 9297 §5.2 error codes used in this slice. -/
inductive H3Error where
  | frameUnexpected | missingSettings | frameError | settingsError | datagramError
  | generalProtocolError
  deriving DecidableEq, Repr

/-- The receiving endpoint. -/
inductive Role where
  | client | server
  deriving DecidableEq, Repr

/-- The stream a frame arrives on. -/
inductive StreamKind where
  | control | request
  deriving DecidableEq, Repr

/-- What the receiver does with a frame type: process it, ignore it (§9), or fail with one of
the listed codes (several clauses can apply to one frame). -/
inductive Verdict where
  | process | ignore | error (codes : List H3Error)
  deriving DecidableEq, Repr

namespace Spec

/-- Table 2 of §11.2.1: the frame types RFC 9114 defines. -/
def defined (t : Nat) : Bool := t = 0x00 ∨ t = 0x01 ∨ t = 0x03 ∨ t = 0x04 ∨ t = 0x05 ∨ t = 0x07 ∨ t = 0x0d

/-- §7.2.8, §11.2.1: frame types reserved because HTTP/2 used them. -/
def reservedH2 (t : Nat) : Bool := t = 0x02 ∨ t = 0x06 ∨ t = 0x08 ∨ t = 0x09

/-- The receiver's verdict on a frame of type `t`. Control stream: SETTINGS first (§6.2.1), only
once (§7.2.4); no DATA, HEADERS or PUSH_PROMISE (§7.2.1, §7.2.2, §7.2.5); a client rejects
MAX_PUSH_ID (§7.2.7). Both roles process CANCEL_PUSH there, because §7.2.3 has both endpoints
send it ("A server sends a CANCEL_PUSH frame to indicate that it will not be fulfilling a promise
that was previously sent"; "If the client receives a CANCEL_PUSH frame, that frame might identify
a push ID that has not yet been mentioned by a PUSH_PROMISE frame") and makes it an error only on
a stream other than the control stream. Request stream: no CANCEL_PUSH, SETTINGS, GOAWAY or
MAX_PUSH_ID (§7.2.3, §7.2.4, §7.2.6, §7.2.7); a server rejects PUSH_PROMISE (§7.2.5); after
CONNECT only DATA among the known types (§4.4). Everywhere: reserved HTTP/2 types are errors
(§7.2.8) and other unknown types are ignored (§9). Push IDs and stream IDs in frame payloads
(H3_ID_ERROR) are not checked here. -/
def frameVerdict (role : Role) (kind : StreamKind) (settingsSeen connect : Bool) (t : Nat) : Verdict :=
  match kind with
  | .control =>
    let unexpected : Bool := reservedH2 t || t = 0x00 || t = 0x01 || t = 0x05 ||
      (role == .client && t = 0x0d) || (settingsSeen && t = 0x04)
    if !settingsSeen && t ≠ 0x04 then
      .error ([.missingSettings] ++ if unexpected then [.frameUnexpected] else [])
    else if unexpected then .error [.frameUnexpected]
    else if defined t then .process else .ignore
  | .request =>
    if reservedH2 t || t = 0x03 || t = 0x04 || t = 0x07 || t = 0x0d || (role == .server && t = 0x05) ||
        (connect && defined t && t ≠ 0x00) then .error [.frameUnexpected]
    else if defined t then .process else .ignore

/-- §7.2.4: a SETTINGS payload is a sequence of (identifier, value) integer pairs that fills it
exactly; anything else is a frame error (`none`). -/
def settingsPairs (bs : List UInt8) : Option (List (Nat × Nat)) :=
  if _h : bs = [] then some []
  else
    match hv : varint bs with
    | none => none
    | some (id, n) =>
      match varint (bs.drop n) with
      | none => none
      | some (v, k) =>
        have : 1 ≤ n := (varint_length hv).1
        (settingsPairs (bs.drop (n + k))).map ((id, v) :: ·)
termination_by bs.length
decreasing_by
  have : bs.length ≠ 0 := fun h0 => _h (List.length_eq_zero_iff.mp h0)
  simp only [List.length_drop]; omega

/-- §7.2.4.1, §11.2.2: setting identifiers reserved because HTTP/2 used them. -/
def reservedSetting (id : Nat) : Bool := id = 0x00 ∨ id = 0x02 ∨ id = 0x03 ∨ id = 0x04 ∨ id = 0x05

/-- The receiver's check of parsed settings: a reserved identifier (§7.2.4.1) or a
SETTINGS_H3_DATAGRAM value other than 0 or 1 (RFC 9297 §2.1.1) is H3_SETTINGS_ERROR; unknown
identifiers are ignored (§7.2.4). A receiver MAY also reject duplicates; this reading does not.

The two QPACK settings take any value. RFC 9204 §5 defines them with defaults and no upper bound:
"SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01): The default value is zero. See Section 3.2 for usage.
This is the equivalent of the SETTINGS_HEADER_TABLE_SIZE from HTTP/2." and
"SETTINGS_QPACK_BLOCKED_STREAMS (0x07): The default value is zero. See Section 2.1.2." Every value
is a QUIC variable-length integer (§7.2.4: "Each parameter consists of a setting identifier and a
value, both encoded as QUIC variable-length integers."). RFC 9114 Appendix A.3 says settings
ported from HTTP/2 "might choose to redefine their value to limit it to 30 bits"; RFC 9204 §5
does not. -/
def settingsCheck : List (Nat × Nat) → Option H3Error
  | [] => none
  | (id, v) :: rest =>
    if reservedSetting id || (id = 0x33 && v > 1) then some .settingsError else settingsCheck rest

end Spec

end ProxygenH3
