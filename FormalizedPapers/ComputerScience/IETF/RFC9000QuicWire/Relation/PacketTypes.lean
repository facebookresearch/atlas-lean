/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.PacketTypes
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Model.PacketTypes
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# mvfst's per-packet-type frame checks against RFC 9000 §12.4 Table 3

For every frame type RFC 9000 defines and every packet type, mvfst's server rejects the
frame exactly when Table 3 (with erratum 7365) does not permit it, except for
CONNECTION_CLOSE type 0x1d in Initial and Handshake packets, which it accepts. The
client check agrees on Initial and Handshake packets with the same exception.
-/

namespace Quic.Relation

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Mvfst Quic.Spec

/-- mvfst's decision for frame type `t` in packet type `p` is Table 3's. -/
def tableAgrees (rejects : FrameVariant → PacketType → Bool) (t : Nat) (p : PacketType) : Bool :=
  match frameVariant t, permitted t p with
  | some v, some ok => rejects v p == !ok
  | _, _ => false

/-- The one cell where mvfst differs: CONNECTION_CLOSE 0x1d before 1-RTT. -/
def appCloseBeforeOneRtt (t : Nat) (p : PacketType) : Bool :=
  t == 0x1d && (p == .initial || p == .handshake)

theorem server_table3 : ∀ t : Fin 0x1f,
    ∀ p ∈ [PacketType.initial, .handshake, .zeroRtt, .oneRtt],
      tableAgrees serverRejects t.val p = !appCloseBeforeOneRtt t.val p := by
  decide

theorem client_table3 : ∀ t : Fin 0x1f, ∀ p ∈ [PacketType.initial, .handshake, .oneRtt],
    tableAgrees clientRejects t.val p = !appCloseBeforeOneRtt t.val p := by
  decide

/-- Divergence: an application CONNECTION_CLOSE (0x1d) in an Initial or Handshake packet
is accepted by both sides of mvfst, where §12.4 requires PROTOCOL_VIOLATION. -/
theorem appClose_initial_accepted :
    frameVariant 0x1d = some .connectionClose ∧
      permitted 0x1d .initial = some false ∧ permitted 0x1d .handshake = some false ∧
      serverRejects .connectionClose .initial = false ∧
      serverRejects .connectionClose .handshake = false ∧
      clientRejects .connectionClose .initial = false ∧
      clientRejects .connectionClose .handshake = false := by
  decide

/-- §12.4: every frame type RFC 9000 defines is decoded; reserved types in between
(0x1f..0x23 are not RFC 9000 types) fall to "Unknown frame". -/
theorem rfc9000_types_decoded : ∀ t : Fin 0x1f, (frameVariant t.val).isSome := by
  decide

/-- Divergence: the server rejects NEW_TOKEN with PROTOCOL_VIOLATION in Initial, Handshake
and 0-RTT packets, as §19.7 requires, but ignores it in 1-RTT packets. -/
theorem serverNewToken_oneRtt :
    (∀ p ∈ [PacketType.initial, .handshake, .zeroRtt],
      Mvfst.serverNewToken p = Spec.serverNewToken p) ∧
    Mvfst.serverNewToken .oneRtt = .ok () ∧
    Spec.serverNewToken .oneRtt = .error .PROTOCOL_VIOLATION := by
  decide

end Quic.Relation
