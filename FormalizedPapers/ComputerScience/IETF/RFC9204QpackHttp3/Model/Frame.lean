/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/HQControlCodec.cpp`, `proxygen/lib/http/codec/HQStreamCodec.cpp`, `proxygen/lib/http/codec/HQFramedCodec.cpp`, `proxygen/lib/http/codec/HQFramer.cpp` and `proxygen/lib/http/codec/HQFramer.h` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Varint

/-!
# Proxygen's HTTP/3 frame admission and SETTINGS parsing

`HQControlCodec::checkFrameAllowed` (HQControlCodec.cpp:34-83), `HQStreamCodec::checkFrameAllowed`
(HQStreamCodec.cpp:73-104) with `isKnownFrameType` (:27-46), the unknown-type skip of
`HQFramedCodec::onFramedIngress` with `maxFrameLength` (HQFramedCodec.cpp:35-56, 159-168),
`hq::parseSettings` with `decodeSettingValue` (HQFramer.cpp:85-145), and the value checks of
`HQControlCodec::parseSettings` (HQControlCodec.cpp:92-145). Frame types are the decoded
`uint64_t`; the enumerators are HQFramer.h:56-87 and 98-111.
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Model

/-- Proxygen's extension frame types: PRIORITY_UPDATE (RFC 9218), its pre-RFC codes, and the
WebTransport stream signal. -/
def extensionType (t : Nat) : Bool := t = 0xF0700 ∨ t = 0xF0701 ∨ t = 0xF700 ∨ t = 0xF701 ∨ t = 0x41

/-- `HQControlCodec::checkFrameAllowed` on the control stream; `client` is an UPSTREAM codec. Its
only role checks are MAX_PUSH_ID (HQControlCodec.cpp:61-67) and PRIORITY_UPDATE (:69-79), so
CANCEL_PUSH passes for both roles. -/
def controlCheck (role : Role) (settingsSeen : Bool) (t : Nat) : Option H3Error :=
  if t = 0x00 ∨ t = 0x01 ∨ t = 0x05 ∨ t = 0x41 then some .frameUnexpected
  else if !settingsSeen ∧ t ≠ 0x04 then some .missingSettings
  else if settingsSeen ∧ t = 0x04 then some .frameUnexpected
  else if role = .client ∧ t = 0x0d then some .frameUnexpected
  else if role = .client ∧ (t = 0xF0700 ∨ t = 0xF0701 ∨ t = 0xF701 ∨ t = 0xF700) then some .frameUnexpected
  else none

/-- `isKnownFrameType` (HQStreamCodec.cpp:27-46). -/
def isKnownFrameType (t : Nat) : Bool :=
  t = 0x00 ∨ t = 0x01 ∨ t = 0x03 ∨ t = 0x04 ∨ t = 0x05 ∨ t = 0x07 ∨ t = 0x0d ∨ extensionType t

/-- `HQStreamCodec::checkFrameAllowed`; `server` is a DOWNSTREAM codec. -/
def streamCheck (role : Role) (connect : Bool) (t : Nat) : Option H3Error :=
  if connect ∧ t ≠ 0x00 ∧ isKnownFrameType t then some .frameUnexpected
  else if t = 0x04 ∨ t = 0x07 ∨ t = 0x0d ∨ t = 0x03 ∨ t = 0xF0700 ∨ t = 0xF0701 ∨ t = 0xF700 ∨
      t = 0xF701 ∨ t = 0x41 then some .frameUnexpected
  else if t = 0x05 ∧ role = .server then some .frameUnexpected
  else none

/-- `maxFrameLength(type)` is not `none`: the frame is parsed rather than skipped. -/
def parsed (t : Nat) : Bool :=
  t = 0x00 ∨ t = 0x01 ∨ t = 0x05 ∨ t = 0x03 ∨ t = 0x07 ∨ t = 0x0d ∨ t = 0x04 ∨ t = 0xF0700 ∨
    t = 0xF0701 ∨ t = 0xF700 ∨ t = 0xF701

/-- The frame-type step of `onFramedIngress`: `checkFrameAllowed`, then skip unknown types. -/
def frameVerdict (role : Role) (kind : StreamKind) (settingsSeen connect : Bool) (t : Nat) : Verdict :=
  match (match kind with
    | .control => controlCheck role settingsSeen t
    | .request => streamCheck role connect t) with
  | some e => .error [e]
  | none => if parsed t then .process else .ignore

/-- The identifiers `decodeSettingValue` keeps (HQFramer.cpp:100-114). -/
def knownSetting (id : Nat) : Bool :=
  id = 0x01 ∨ id = 0x06 ∨ id = 0x07 ∨ id = 0x08 ∨ id = 0x276 ∨ id = 0x33 ∨ id = 0x2b603742 ∨
    id = 0x14e9cd29 ∨ id = 0x2b61 ∨ id = 0x2b64 ∨ id = 0x2b65 ∨ id = 0x2c7cf000

/-- `hq::parseSettings` on a payload of exactly the frame length: each `decodeQuicInteger` may
read at most the bytes left in the frame; a failure is HTTP_FRAME_ERROR; unknown identifiers
are dropped. -/
def parseSettings (bs : List UInt8) : Except H3Error (List (UInt64 × UInt64)) :=
  if _h : bs = [] then .ok []
  else
    match hv : decodeQuicInteger bs bs.length with
    | none => .error .frameError
    | some (id, n) =>
      match decodeQuicInteger (bs.drop n) (bs.length - n) with
      | none => .error .frameError
      | some (v, k) =>
        have : 1 ≤ n := decodeQuicInteger_pos hv
        (parseSettings (bs.drop (n + k))).map fun l => if knownSetting id.toNat then (id, v) :: l else l
termination_by bs.length
decreasing_by
  have : bs.length ≠ 0 := fun h0 => _h (List.length_eq_zero_iff.mp h0)
  simp only [List.length_drop]; omega

/-- The value checks of `HQControlCodec::parseSettings`: the boolean settings must be 0 or 1. -/
def settingsCheck : List (UInt64 × UInt64) → Option H3Error
  | [] => none
  | (id, v) :: rest =>
    if (id.toNat = 0x08 ∨ id.toNat = 0x276 ∨ id.toNat = 0x33 ∨ id.toNat = 0x2b603742 ∨
        id.toNat = 0x2c7cf000) ∧ v > 1 then some .settingsError
    else settingsCheck rest

end Model

end ProxygenH3
