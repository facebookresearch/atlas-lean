/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code

/-!
# RFC 9000 §12.4 Table 3: frame types and the packets that may carry them

The "Pkts" column of Table 3 with Verified erratum 7365 applied (RETIRE_CONNECTION_ID,
0x19, is `___1`, not `__01`). §12.4: "An endpoint MUST treat receipt of a frame in a
packet type that is not permitted as a connection error of type PROTOCOL_VIOLATION";
§12.5 lets a server treat the frames not permitted in 0-RTT that way (MAY).
-/

namespace Quic.Spec

/-- Table 3 "Pkts" for the frame types RFC 9000 defines (0x00-0x1e); `none` for other
types. `ih` (CONNECTION_CLOSE): only type 0x1c in Initial and Handshake. -/
def permitted (type : Nat) (p : PacketType) : Option Bool :=
  let ih01 := true
  let ih_1 := p ≠ .zeroRtt
  let __01 := p = .zeroRtt ∨ p = .oneRtt
  let ___1 := p = .oneRtt
  if type ≤ 0x01 then some ih01                      -- PADDING, PING
  else if type ≤ 0x03 then some ih_1                 -- ACK
  else if type ≤ 0x05 then some __01                 -- RESET_STREAM, STOP_SENDING
  else if type = 0x06 then some ih_1                 -- CRYPTO
  else if type = 0x07 then some ___1                 -- NEW_TOKEN
  else if type ≤ 0x18 then some __01                 -- STREAM .. NEW_CONNECTION_ID
  else if type = 0x19 then some ___1                 -- RETIRE_CONNECTION_ID (erratum 7365)
  else if type = 0x1a then some __01                 -- PATH_CHALLENGE
  else if type = 0x1b then some ___1                 -- PATH_RESPONSE
  else if type = 0x1c then some ih01                 -- CONNECTION_CLOSE (transport)
  else if type = 0x1d then some __01                 -- CONNECTION_CLOSE (application)
  else if type = 0x1e then some ___1                 -- HANDSHAKE_DONE
  else none

/-- §19.7: "A server MUST treat receipt of a NEW_TOKEN frame as a connection error of type
PROTOCOL_VIOLATION", in every packet type. -/
def serverNewToken (_p : PacketType) : Except Code Unit := .error .PROTOCOL_VIOLATION

end Quic.Spec
