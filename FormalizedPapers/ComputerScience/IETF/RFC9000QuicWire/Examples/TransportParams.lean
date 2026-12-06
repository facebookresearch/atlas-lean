/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.Frames
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.PacketTypes
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.TransportParams
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.FlowControl
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.StreamStates

/-! RFC 9000 §18 transport parameters: accepted sets, bounds, and the divergence
witnesses. Lookups are written as lists of (identifier, value) pairs. -/

namespace QuicWireTest.TransportParams

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Spec Quic.Mvfst Quic.Relation

/-- The lookup of an association list of parameters. -/
def lk (ps : List (Nat × List UInt8)) : Lookup := fun id => (ps.find? (·.1 == id)).map (·.2)

/-- A 4-octet connection ID. -/
def cid : List UInt8 := [1, 2, 3, 4]
/-- Another 4-octet connection ID. -/
def scid : List UInt8 := [5, 6, 7, 8]
/-- A 16-octet stateless reset token. -/
def token16 : List UInt8 := List.replicate 16 0xab

/-- A client's parameters: initial_source_connection_id, initial_max_data 1024,
ack_delay_exponent 3, max_udp_payload_size 1200. -/
def clientTPs : List (Nat × List UInt8) :=
  [(0x0f, cid), (0x04, [0x44, 0x00]), (0x0a, [0x03]), (0x03, [0x44, 0xb0])]

theorem client_tps_accepted :
    processClientInitialParams (lk clientTPs) true cid = .ok () ∧
      serverValid (lk clientTPs) cid = true := by decide

/-- The §18 encoding of those parameters parses back to them. -/
theorem client_tps_parse :
    parseTPs [0x0f, 0x04, 1, 2, 3, 4, 0x04, 0x02, 0x44, 0x00, 0x0a, 0x01, 0x03,
        0x03, 0x02, 0x44, 0xb0] =
      some [⟨0x0f, cid⟩, ⟨0x04, [0x44, 0x00]⟩, ⟨0x0a, [0x03]⟩, ⟨0x03, [0x44, 0xb0]⟩] ∧
    parseTPs [0x0f, 0x04, 1, 2, 3] = none := by decide

/-- The §18.2 bounds reject on both sides: ack_delay_exponent 21, max_ack_delay 2^14,
active_connection_id_limit 1, max_udp_payload_size 1199, and a wrong
initial_source_connection_id. -/
theorem bounds_rejected :
    let bad := [(0x0a, [21]), (0x0b, [0x80, 0x00, 0x40, 0x00]), (0x0e, [0x01]),
      (0x03, [0x44, 0xaf]), (0x0f, scid)]
    (bad.map fun p => (processClientInitialParams (lk (p :: clientTPs)) true cid,
        serverValid (lk (p :: clientTPs)) cid)) =
      List.replicate 5 (.error .TRANSPORT_PARAMETER_ERROR, false) := by decide

/-- §18.2: a server MUST reject server-only parameters from a client. mvfst reads them
as integers and rejects only a nonzero leading integer, so a stateless_reset_token or
original_destination_connection_id whose first byte is 0x00 is accepted. -/
theorem serverOnly_leading_zero_accepted :
    processClientInitialParams (lk ((0x02, 0x00 :: List.replicate 15 0xab) :: clientTPs)) true cid =
        .ok () ∧
      serverValid (lk ((0x02, 0x00 :: List.replicate 15 0xab) :: clientTPs)) cid = false ∧
      processClientInitialParams (lk ((0x00, [0x00, 0x11, 0x22]) :: clientTPs)) true cid = .ok () ∧
      processClientInitialParams (lk ((0x02, token16) :: clientTPs)) true cid =
        .error .TRANSPORT_PARAMETER_ERROR := by decide



/-- §18.2: disable_active_migration is zero-length; the server never reads it. -/
theorem disableMigration_value_accepted :
    processClientInitialParams (lk ((0x0c, [0x01]) :: clientTPs)) true cid = .ok () ∧
      serverValid (lk ((0x0c, [0x01]) :: clientTPs)) cid = false := by decide

/-- §7.4 duplicates: two orders the sort abstraction allows for the same extension keep
different ack_delay_exponent values, so the model accepts or rejects the same bytes
depending on the sort (on the server path; the client uses the same decoder). The RFC
reading rejects the duplicate. -/
theorem duplicate_outcome_depends_on_sort :
    let a3 : TransportParameter := ⟨0x0a, [3]⟩
    let a21 : TransportParameter := ⟨0x0a, [21]⟩
    let i : TransportParameter := ⟨0x0f, cid⟩
    processClientInitialParams (findParameter (dedupAdjacent [a3, a21, i])) true cid = .ok () ∧
      processClientInitialParams (findParameter (dedupAdjacent [a21, a3, i])) true cid =
        .error .TRANSPORT_PARAMETER_ERROR ∧
      ¬([a3, a21, i].map (·.parameter)).Nodup := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- A server's parameters: initial and original connection IDs, a stateless reset
token, max_udp_payload_size 1200. -/
def serverTPs : List (Nat × List UInt8) :=
  [(0x0f, scid), (0x00, cid), (0x02, token16), (0x03, [0x44, 0xb0])]

theorem server_tps_accepted :
    processServerInitialParams (lk serverTPs) true scid cid = .ok () ∧
      clientValid (lk serverTPs) scid cid none = true := by decide

/-- §18.2: max_udp_payload_size 0 is invalid; the client treats it as absent. -/
theorem client_maxUdpPayload_zero_accepted :
    processServerInitialParams (lk ((0x03, [0x00]) :: serverTPs)) true scid cid = .ok () ∧
      clientValid (lk ((0x03, [0x00]) :: serverTPs)) scid cid none = false := by decide

/-- §7.3: retry_source_connection_id without a Retry is an error; the client never
reads the parameter. -/
theorem client_retrySourceCid_ignored :
    processServerInitialParams (lk ((0x10, [9, 9]) :: serverTPs)) true scid cid = .ok () ∧
      clientValid (lk ((0x10, [9, 9]) :: serverTPs)) scid cid none = false := by decide

/-- §4.6: initial_max_streams_bidi above 2^60 MUST be TRANSPORT_PARAMETER_ERROR; the
client closes with STREAM_LIMIT_ERROR (the server maps it to TRANSPORT_PARAMETER_ERROR). -/
theorem client_maxStreams_code :
    processServerInitialParams (lk ((0x08, [0xd0, 0, 0, 0, 0, 0, 0, 1]) :: serverTPs)) true scid cid =
        .error .STREAM_LIMIT_ERROR ∧
      clientValid (lk ((0x08, [0xd0, 0, 0, 0, 0, 0, 0, 1]) :: serverTPs)) scid cid none = false ∧
      processClientInitialParams (lk ((0x08, [0xd0, 0, 0, 0, 0, 0, 0, 1]) :: clientTPs)) true cid =
        .error .TRANSPORT_PARAMETER_ERROR := by decide

/-- §7.4: an integer value with bytes after the integer is invalid; the server and the
client both ignore the extra bytes. -/
theorem integer_trailing_bytes_accepted :
    processClientInitialParams (lk ((0x04, [0x01, 0xff]) :: clientTPs)) true cid = .ok () ∧
      serverValid (lk ((0x04, [0x01, 0xff]) :: clientTPs)) cid = false ∧
      processServerInitialParams (lk ((0x04, [0x01, 0xff]) :: serverTPs)) true scid cid = .ok () ∧
      clientValid (lk ((0x04, [0x01, 0xff]) :: serverTPs)) scid cid none = false := by decide

/-- Outside the `hint` hypothesis of the agreement theorems: an empty or truncated
integer value (max_idle_timeout here) is rejected by the server model and by the spec. -/
theorem integer_malformed_rejected :
    processClientInitialParams (lk ((0x01, []) :: clientTPs)) true cid =
        .error .TRANSPORT_PARAMETER_ERROR ∧
      serverValid (lk ((0x01, []) :: clientTPs)) cid = false ∧
      processClientInitialParams (lk ((0x01, [0x40]) :: clientTPs)) true cid =
        .error .TRANSPORT_PARAMETER_ERROR ∧
      serverValid (lk ((0x01, [0x40]) :: clientTPs)) cid = false := by decide

/-- The §18 encoding of the client's parameters is accepted as a server: it parses, its
identifiers are distinct, and the values are valid. -/
theorem acceptsAsServer_good :
    acceptsAsServer [0x0f, 0x04, 1, 2, 3, 4, 0x04, 0x02, 0x44, 0x00, 0x0a, 0x01, 0x03,
      0x03, 0x02, 0x44, 0xb0] cid = true := by decide

/-- A truncated encoding and a repeated identifier are both rejected as a server. -/
theorem acceptsAsServer_rejected :
    acceptsAsServer [0x0f, 0x04, 1, 2, 3] cid = false ∧
      acceptsAsServer [0x0f, 0x04, 1, 2, 3, 4, 0x0f, 0x04, 1, 2, 3, 4] cid = false := by
  decide

/-- The model decoder reads the good encoding in wire order. -/
theorem decodeVarintParams_good :
    decodeVarintParams id [0x0f, 0x04, 1, 2, 3, 4, 0x04, 0x02, 0x44, 0x00, 0x0a, 0x01, 0x03,
      0x03, 0x02, 0x44, 0xb0] =
      some [⟨0x0f, cid⟩, ⟨0x04, [0x44, 0x00]⟩, ⟨0x0a, [0x03]⟩, ⟨0x03, [0x44, 0xb0]⟩] := by
  decide

/-- Adjacent duplicates keep the first value. -/
theorem decodeVarintParams_duplicate :
    decodeVarintParams id [0x04, 0x02, 0x44, 0x00, 0x04, 0x02, 0x44, 0x01] =
      some [⟨0x04, [0x44, 0x00]⟩] := by decide

/-- Under a fixed reversed order, deduplication keeps the value that comes first after
sorting: the second wire occurrence. -/
theorem decodeVarintParams_reversed_order :
    decodeVarintParams List.reverse [0x04, 0x02, 0x44, 0x00, 0x04, 0x02, 0x44, 0x01,
      0x03, 0x01, 0x03] =
      some [⟨0x03, [0x03]⟩, ⟨0x04, [0x44, 0x01]⟩] := by decide

end QuicWireTest.TransportParams
