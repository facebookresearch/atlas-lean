/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Ric
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Table
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Ric
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Table
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Ric
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Table
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Bhttp
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Bhttp
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Bhttp
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Examples.Varint

/-! RFC 9114, 9297, 9298 and 9292 examples, boundaries, counterexamples for D6-D8 and D10, and
the D9, D14 and D17 source observations. -/

namespace ProxygenH3.Test

attribute [local instance] Quic.Mvfst.decEqExcept

/-- §6.2.1, §7.2.4: SETTINGS first, and only once, on the control stream. -/
theorem control_stream_examples :
    Model.frameVerdict .server .control false false 0x04 = .process ∧
    Model.frameVerdict .server .control false false 0x07 = .error [.missingSettings] ∧
    Model.frameVerdict .server .control true false 0x04 = .error [.frameUnexpected] ∧
    Model.frameVerdict .server .control true false 0x00 = .error [.frameUnexpected] ∧
    Model.frameVerdict .client .control true false 0x0d = .error [.frameUnexpected] ∧
    Model.frameVerdict .server .control true false 0x21 = .ignore := by decide

/-- §7.2.3: either endpoint sends CANCEL_PUSH, so a client processes one on the control stream,
in the RFC (`Spec.frameVerdict`) and in Proxygen, whose `checkFrameAllowed` role-checks only
MAX_PUSH_ID and PRIORITY_UPDATE (HQControlCodec.cpp:61-79); on a request stream it is
H3_FRAME_UNEXPECTED. -/
theorem cancel_push_examples :
    Spec.frameVerdict .client .control true false 0x03 = .process ∧
    Model.frameVerdict .client .control true false 0x03 = .process ∧
    Spec.frameVerdict .server .control true false 0x03 = .process ∧
    Model.frameVerdict .server .control true false 0x03 = .process ∧
    Spec.frameVerdict .client .request false false 0x03 = .error [.frameUnexpected] ∧
    Model.frameVerdict .client .request false false 0x03 = .error [.frameUnexpected] := by decide

/-- §7.2.3-7.2.7, §4.4: frames a request stream rejects. -/
theorem request_stream_examples :
    Model.frameVerdict .server .request false false 0x04 = .error [.frameUnexpected] ∧
    Model.frameVerdict .server .request false false 0x05 = .error [.frameUnexpected] ∧
    Model.frameVerdict .client .request false false 0x05 = .process ∧
    Model.frameVerdict .server .request false true 0x01 = .error [.frameUnexpected] ∧
    Model.frameVerdict .server .request false true 0x00 = .process := by decide

/-- **D6.** Type 0x02 (HTTP/2 PRIORITY) is ignored; §7.2.8 requires H3_FRAME_UNEXPECTED. -/
theorem d6_reserved_type :
    Model.frameVerdict .server .request false false 0x02 = .ignore ∧
    Spec.frameVerdict .server .request false false 0x02 = .error [.frameUnexpected] := by decide

/-- **D14**, a source observation. A client stream codec never sets its CONNECT flag (a server
codec sets it on receiving CONNECT), so after a completed CONNECT it still processes HEADERS;
§4.4 requires H3_FRAME_UNEXPECTED. The codec state is not modeled: this evaluates the client
codec's verdict with the flag unset and the RFC's verdict after CONNECT. -/
theorem d14_client_connect :
    Model.frameVerdict .client .request false false 0x01 = .process ∧
    Spec.frameVerdict .client .request false true 0x01 = .error [.frameUnexpected] := by decide

/-- A SETTINGS payload with SETTINGS_QPACK_MAX_TABLE_CAPACITY 4096 and
SETTINGS_QPACK_BLOCKED_STREAMS 100; a payload ending inside a pair is a frame error. -/
theorem settings_examples :
    Spec.settingsPairs [0x01, 0x50, 0x00, 0x07, 0x40, 0x64] = some [(1, 4096), (7, 100)] ∧
    Model.parseSettings [0x01, 0x50, 0x00, 0x07, 0x40, 0x64] = .ok [(1, 4096), (7, 100)] ∧
    Spec.settingsPairs [0x01, 0x50] = none ∧
    Model.parseSettings [0x01, 0x50] = .error .frameError := by decide +kernel

/-- **D7.** Setting 0x02 (HTTP/2 ENABLE_PUSH) is ignored; §7.2.4.1 requires H3_SETTINGS_ERROR. -/
theorem d7_reserved_setting :
    Spec.settingsPairs [0x02, 0x00] = some [(2, 0)] ∧ Spec.settingsCheck [(2, 0)] = some .settingsError ∧
    Model.parseSettings [0x02, 0x00] = .ok [] ∧ Model.settingsCheck [] = none := by decide +kernel

/-- RFC 9297 §2.1.1: SETTINGS_H3_DATAGRAM must be 0 or 1. -/
theorem datagram_setting :
    Model.settingsCheck [(0x33, 2)] = some .settingsError ∧ Spec.settingsCheck [(0x33, 2)] = some .settingsError ∧
    Model.settingsCheck [(0x33, 1)] = none := by decide

/-- RFC 9204 §5 sets no upper bound on SETTINGS_QPACK_MAX_TABLE_CAPACITY or
SETTINGS_QPACK_BLOCKED_STREAMS: the RFC accepts the values `2^30` and `2^16`, and so does
Proxygen. -/
theorem qpack_settings_unbounded :
    Spec.settingsCheck [(0x01, 2 ^ 30)] = none ∧ Model.settingsCheck [(0x01, 0x40000000)] = none ∧
    Spec.settingsCheck [(0x07, 2 ^ 16)] = none ∧ Model.settingsCheck [(0x07, 0x10000)] = none := by
  decide

/-- **D8.** Quarter Stream ID `2^60` is rejected, with HTTP_GENERAL_PROTOCOL_ERROR where RFC 9297
§2.1 names H3_DATAGRAM_ERROR (RFC 9114 §8.1 permits the generic code); Quarter Stream ID 1 is
stream 4. -/
theorem d8_quarter_stream_id :
    Model.h3Datagram [0xd0, 0, 0, 0, 0, 0, 0, 0] = .error .generalProtocolError ∧
    Spec.h3Datagram [0xd0, 0, 0, 0, 0, 0, 0, 0] = .error .datagramError ∧
    Model.h3Datagram [0x01, 0xaa] = .ok (4, [0xaa]) ∧ Spec.h3Datagram [0x01, 0xaa] = .ok (4, [0xaa]) := by
  decide

/-- RFC 9298 §5: Context ID 0, in any encoding, carries the UDP payload; others are dropped. -/
theorem context_id_examples :
    Model.stripContextId [0x00, 0x01, 0x02] = some [0x01, 0x02] ∧
    Model.stripContextId [0x40, 0x00, 0x07] = some [0x07] ∧
    Model.stripContextId [0x02, 0x07] = none ∧ Spec.udpPayload [0x02, 0x07] = .drop ∧
    Model.stripContextId [] = none := by decide

/-- **D9**, a source observation. `stripContextId` returns a Context ID 0 payload longer than
65527 octets, for which RFC 9298 §5 requires aborting the stream; aborting would be the job of the
helper's callers, which are not modeled. -/
theorem d9_long_udp_payload (p : List UInt8) (hp : 65527 < p.length) :
    Spec.udpPayload (0x00 :: p) = .abort ∧ Model.stripContextId (0x00 :: p) = some p := by
  constructor
  · have hv : Spec.varint (0x00 :: p) = some (0, 1) := varint_append (bs := [0x00]) p (by decide)
    simp [Spec.udpPayload, hv]; omega
  · exact strip_prepend p

/-- RFC 9297 §3.2: a DATAGRAM capsule (type 0) with a 2-octet value. -/
theorem capsule_example :
    Spec.capsules (fun _ => true) (fun _ _ => true) [0x00, 0x02, 0xaa, 0xbb] = some [(0, 2)] ∧
    (Model.onIngress (fun _ => true) (fun _ _ => true) .init [0x00, 0x02, 0xaa, 0xbb] true).2 =
      [.capsule 0 2] := by decide +kernel

/-- **D17**, a source observation. `onCapsule` fires at every capsule header, so an empty capsule
of unknown type 0x21 is reported as `.capsule 33 0` and then skipped: even with a `valid` that
rejects every value there is no error, so no value was parsed. RFC 9297 §3.2: "Endpoints that
receive a Capsule with an unknown Capsule Type MUST silently drop that Capsule and skip over it to
parse the next Capsule." The callback is local and nothing reaches the peer; whether its consumers
surface the unknown capsule is not modeled. -/
theorem d17_unknown_capsule_header :
    (Model.onIngress (fun _ => false) (fun _ _ => false) .init [0x21, 0x00] true).2 =
      [.capsule 33 0] ∧
    (Model.onIngress (fun _ => false) (fun _ _ => false) .init [0x21, 0x00] true).1.err = none ∧
    Spec.capsules (fun _ => false) (fun _ _ => false) [0x21, 0x00] = some [(33, 0)] := by
  decide +kernel

/-- **D10a.** A stream ending inside a capsule of unknown type is accepted, even in one read;
RFC 9297 §3.3 makes it malformed. -/
theorem d10_truncated_skipped :
    Spec.capsules (fun _ => false) (fun _ _ => true) [0x21, 0x05, 0xaa, 0xbb] = none ∧
    (Model.onIngress (fun _ => false) (fun _ _ => true) .init [0x21, 0x05, 0xaa, 0xbb] true).2 =
      [.capsule 0x21 5] := by decide +kernel

/-- **D10b.** A capsule header whose value never arrives is an error when the end of the stream
comes with the header, and accepted when the end comes in a later, empty read. -/
theorem d10_truncated_split :
    Spec.capsules (fun _ => true) (fun _ _ => true) [0x00, 0x03] = none ∧
    (Model.onIngress (fun _ => true) (fun _ _ => true) .init [0x00, 0x03] true).2 =
      [.capsule 0 3, .error .parseUnderflow] ∧
    (Model.feed (fun _ => true) (fun _ _ => true) .init [[0x00, 0x03], []]).2 = [.capsule 0 3] := by
  decide +kernel

/-- RFC 9292 §3.3: framing indicators, minimally and non-minimally encoded. -/
theorem framing_examples :
    Model.framing [0x00] = some (some (true, true), 1) ∧ Model.framing [0x03] = some (some (false, false), 1) ∧
    Model.framing [0x40, 0x02] = some (some (true, false), 2) ∧ Model.framing [0x04] = some (none, 1) := by
  decide

end ProxygenH3.Test
