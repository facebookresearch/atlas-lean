/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Payload

/-! Frame payload rules and SETTINGS values (RFC 9113 §4.1, §6.1-§6.10, §6.5.2) on small frames,
accepted and rejected, checked by `decide`. -/

set_option autoImplicit false

namespace ProxygenH2Test

attribute [local instance] ProxygenH2.decEqExcept

open ProxygenH2 ProxygenH2.Spec

/-- §6.1: a PADDED DATA frame with 2 octets of data and 2 octets of zero padding. -/
example : payload true ⟨5, DATA, PADDED, 1⟩ [2, 104, 105, 0, 0] = some (.ok (.data 2)) := by decide

/-- §6.1: padding as long as the payload is a PROTOCOL_ERROR; the longest allowed padding leaves
no data. -/
example : payload true ⟨3, DATA, PADDED, 1⟩ [3, 0, 0] = some (.error .protocolError) ∧
    payload true ⟨3, DATA, PADDED, 1⟩ [2, 0, 0] = some (.ok (.data 0)) := by decide

/-- §6.1: nonzero padding is rejected only under the strict reading. -/
example : payload true ⟨3, DATA, PADDED, 1⟩ [1, 7, 9] = some (.error .protocolError) ∧
    payload false ⟨3, DATA, PADDED, 1⟩ [1, 7, 9] = some (.ok (.data 1)) := by decide

/-- §6.1, §4.2: DATA on stream 0, and a PADDED DATA frame with no room for its Pad Length. -/
example : payload true ⟨1, DATA, 0, 0⟩ [0] = some (.error .protocolError) ∧
    payload true ⟨0, DATA, PADDED, 1⟩ [] = some (.error .frameSizeError) := by decide

/-- §6.2: HEADERS with the PRIORITY flag; the 5 priority octets precede the fragment. -/
example : payload true ⟨7, HEADERS, PRIORITY, 3⟩ [0, 0, 0, 0, 15, 0x82, 0x86] =
      some (.ok (.fragment 2)) ∧
    payload true ⟨4, HEADERS, PRIORITY, 3⟩ [0, 0, 0, 0] = some (.error .frameSizeError) := by decide

/-- §6.2: PADDED and PRIORITY together: Pad Length, 5 priority octets, fragment, padding. -/
example : payload true ⟨9, HEADERS, PADDED ||| PRIORITY, 3⟩ [1, 0, 0, 0, 0, 15, 0x82, 0x86, 0] =
      some (.ok (.fragment 2)) := by decide

/-- §6.2, §4.2: in a PADDED HEADERS frame with the PRIORITY flag, padding as long as the payload
is a PROTOCOL_ERROR; shorter padding that leaves no room for the five priority octets makes the
frame too small, a FRAME_SIZE_ERROR. -/
example : payload true ⟨6, HEADERS, PADDED ||| PRIORITY, 1⟩ [6, 0, 0, 0, 0, 0] =
      some (.error .protocolError) ∧
    payload true ⟨6, HEADERS, PADDED ||| PRIORITY, 1⟩ [1, 0, 0, 0, 0, 0] =
      some (.error .frameSizeError) ∧
    payload true ⟨7, HEADERS, PADDED ||| PRIORITY, 1⟩ [1, 0, 0, 0, 0, 0, 0] =
      some (.ok (.fragment 0)) := by decide

/-- §6.6, §4.2: the same two cases for a PADDED PUSH_PROMISE and its four-octet promised
stream. -/
example : payload true ⟨5, pushPromise, PADDED, 1⟩ [5, 0, 0, 0, 2] = some (.error .protocolError) ∧
    payload true ⟨5, pushPromise, PADDED, 1⟩ [1, 0, 0, 0, 2] = some (.error .frameSizeError) ∧
    payload true ⟨6, pushPromise, PADDED, 1⟩ [1, 0, 0, 0, 2, 0] = some (.ok (.promise 2 0)) := by
  decide

/-- §6.6: PUSH_PROMISE promising stream 2, and the illegal promised streams 0 and 3. -/
example : payload true ⟨5, pushPromise, 0, 1⟩ [0, 0, 0, 2, 0x82] = some (.ok (.promise 2 1)) ∧
    payload true ⟨5, pushPromise, 0, 1⟩ [0, 0, 0, 0, 0x82] = some (.error .protocolError) ∧
    payload true ⟨5, pushPromise, 0, 1⟩ [0, 0, 0, 3, 0x82] = some (.error .protocolError) := by decide

/-- §6.6: the reserved bit of the Promised Stream ID is ignored. -/
example : payload true ⟨4, pushPromise, 0, 1⟩ [0x80, 0, 0, 4] = some (.ok (.promise 4 0)) := by decide

/-- §6.10: CONTINUATION on stream 0. -/
example : payload true ⟨2, CONTINUATION, endHeaders, 1⟩ [0x82, 0x86] = some (.ok (.fragment 2)) ∧
    payload true ⟨2, CONTINUATION, endHeaders, 0⟩ [0x82, 0x86] = some (.error .protocolError) := by
  decide

/-- §6.5: a SETTINGS frame with two parameters; length not a multiple of 6; nonempty ACK;
nonzero stream. -/
example : payload true ⟨12, SETTINGS, 0, 0⟩ (List.replicate 12 0) = some (.ok (.settings false 2)) ∧
    payload true ⟨5, SETTINGS, 0, 0⟩ (List.replicate 5 0) = some (.error .frameSizeError) ∧
    payload true ⟨6, SETTINGS, ackFlag, 0⟩ (List.replicate 6 0) = some (.error .frameSizeError) ∧
    payload true ⟨0, SETTINGS, ackFlag, 0⟩ [] = some (.ok (.settings true 0)) ∧
    payload true ⟨0, SETTINGS, 0, 1⟩ [] = some (.error .protocolError) := by decide

/-- §6.4: RST_STREAM must be 4 octets and on a nonzero stream. -/
example : payload true ⟨4, rstStreamType, 0, 1⟩ [0, 0, 0, 8] = some (.ok .rstStream) ∧
    payload true ⟨3, rstStreamType, 0, 1⟩ [0, 0, 8] = some (.error .frameSizeError) ∧
    payload true ⟨4, rstStreamType, 0, 0⟩ [0, 0, 0, 8] = some (.error .protocolError) := by decide

/-- §6.7: PING must be 8 octets on stream 0. -/
example : payload true ⟨8, pingType, 0, 0⟩ (List.replicate 8 0) = some (.ok .ping) ∧
    payload true ⟨7, pingType, 0, 0⟩ (List.replicate 7 0) = some (.error .frameSizeError) ∧
    payload true ⟨8, pingType, 0, 1⟩ (List.replicate 8 0) = some (.error .protocolError) := by decide

/-- §6.8: GOAWAY carries at least Last-Stream-ID and Error Code, on stream 0. -/
example : payload true ⟨10, goawayType, 0, 0⟩ (List.replicate 10 0) = some (.ok .goaway) ∧
    payload true ⟨7, goawayType, 0, 0⟩ (List.replicate 7 0) = some (.error .frameSizeError) ∧
    payload true ⟨8, goawayType, 0, 3⟩ (List.replicate 8 0) = some (.error .protocolError) := by decide

/-- §6.9: a WINDOW_UPDATE increment of `2^31 - 1` (reserved bit set and ignored), a zero
increment, and a wrong length. -/
example : payload true ⟨4, windowUpdateType, 0, 0⟩ [0xff, 0xff, 0xff, 0xff] =
      some (.ok (.windowUpdate (2 ^ 31 - 1))) ∧
    payload true ⟨4, windowUpdateType, 0, 1⟩ [0x80, 0, 0, 0] = some (.error .protocolError) ∧
    payload true ⟨5, windowUpdateType, 0, 1⟩ [0, 0, 0, 0, 1] = some (.error .frameSizeError) := by
  decide

/-- §6.3: PRIORITY on stream 0, and with a length other than 5. -/
example : payload true ⟨5, priorityType, 0, 1⟩ [0, 0, 0, 0, 0] = some (.ok .priority) ∧
    payload true ⟨5, priorityType, 0, 0⟩ [0, 0, 0, 0, 0] = some (.error .protocolError) ∧
    payload true ⟨4, priorityType, 0, 1⟩ [0, 0, 0, 0] = some (.error .frameSizeError) := by decide

/-- `payload` answers only for a payload of the announced length: a PRIORITY header announcing 5
octets with none, and a SETTINGS header announcing 6 octets with 3, get no answer. -/
example : payload true ⟨5, priorityType, 0, 1⟩ [] = none ∧
    payload true ⟨6, SETTINGS, 0, 0⟩ [0, 0, 0] = none ∧
    payload true ⟨5, DATA, PADDED, 1⟩ [2] = none := by decide

/-- §4.1: an unknown frame type (here 0x10) is ignored, whatever its flags and stream. -/
example : payload true ⟨3, 0x10, 0xff, 0⟩ [1, 2, 3] = some (.ok .other) := by decide

/-- §6.5.2: SETTINGS_ENABLE_PUSH, SETTINGS_INITIAL_WINDOW_SIZE and SETTINGS_MAX_FRAME_SIZE
boundaries; an unknown identifier is ignored. -/
example : settingError false 2 1 = none ∧ settingError true 2 1 = some .protocolError ∧
    settingError false 2 2 = some .protocolError ∧
    settingError false 4 0 = none ∧ settingError false 4 (2 ^ 31 - 1) = none ∧
    settingError false 4 (2 ^ 31) = some .flowControlError ∧
    settingError false 5 (2 ^ 14 - 1) = some .protocolError ∧
    settingError false 5 (2 ^ 14) = none ∧ settingError false 5 (2 ^ 24 - 1) = none ∧
    settingError false 5 (2 ^ 24) = some .protocolError ∧
    settingError false 0x99 12345 = none := by decide

end ProxygenH2Test
