/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/codec/Decode.cpp`, `quic/codec/Types.h`, `quic/server/state/ServerStateMachine.cpp` and `quic/client/QuicClientTransportLite.cpp` from mvfst (https://github.com/meta/mvfst), commit `a53d98a904db82930a35cb0832313aec15e414e0`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code

/-!
# mvfst frame dispatch and per-packet-type frame checks (model)

- `frameVariant`: the `parseFrame` switch (`quic/codec/Decode.cpp:978-1132`),
  mapping a decoded frame type to the `QuicFrame` alternative its decoder returns
  (`QUIC_FRAME`/`QUIC_SIMPLE_FRAME`, `quic/codec/Types.h:922-956`); any other
  type is "Unknown frame", FRAME_ENCODING_ERROR.
- `serverRejects`: `isUnprotectedPacketFrameInvalid` for Initial and Handshake and
  `isZeroRttPacketFrameInvalid` for 0-RTT (`quic/server/state/
  ServerStateMachine.cpp:68-137`, applied at 1373-1395); 1-RTT packets are not checked.
- `clientRejects`: the client's check on packets that are not 1-RTT
  (`quic/client/QuicClientTransportLite.cpp:476-489`).

Both checks close the connection with PROTOCOL_VIOLATION. They are modeled for the
variants `parseFrame` returns; the switches' `NoopFrame` and write-side `NewTokenFrame`
cases never see a received frame.
-/

namespace Quic.Mvfst

/-- `QuicFrame::Type`, with the `QuicSimpleFrame::Type` of simple frames. -/
inductive FrameVariant where
  | padding | rstStream | connectionClose | maxData | maxStreamData | dataBlocked
  | streamDataBlocked | streamsBlocked | readAck | readStream | readCrypto | readNewToken
  | ping | datagram | timestamp | immediateAck
  | stopSending | pathChallenge | pathResponse | newConnectionId | maxStreams
  | retireConnectionId | handshakeDone | knob | ackFrequency
  deriving DecidableEq, Repr

/-- The `parseFrame` switch over `FrameType` (QuicConstants.h:245-293). -/
def frameVariant (type : Nat) : Option FrameVariant :=
  match type with
  | 0x00 => some .padding
  | 0x01 => some .ping
  | 0x02 | 0x03 => some .readAck
  | 0x04 | 0x24 => some .rstStream
  | 0x05 => some .stopSending
  | 0x06 => some .readCrypto
  | 0x07 => some .readNewToken
  | 0x08 | 0x09 | 0x0a | 0x0b | 0x0c | 0x0d | 0x0e | 0x0f => some .readStream
  | 0x10 => some .maxData
  | 0x11 => some .maxStreamData
  | 0x12 | 0x13 => some .maxStreams
  | 0x14 => some .dataBlocked
  | 0x15 => some .streamDataBlocked
  | 0x16 | 0x17 => some .streamsBlocked
  | 0x18 => some .newConnectionId
  | 0x19 => some .retireConnectionId
  | 0x1a => some .pathChallenge
  | 0x1b => some .pathResponse
  | 0x1c | 0x1d => some .connectionClose
  | 0x1e => some .handshakeDone
  | 0x30 | 0x31 => some .datagram
  | 0x1550 => some .knob
  | 0xac => some .immediateAck
  | 0xaf => some .ackFrequency
  | 0xb0 | 0xb1 | 0x03178307 | 0x03178308 => some .readAck
  | 0xb2 => some .timestamp
  | _ => none

/-- `parseFrame`'s outcome for the frame type alone: an unknown type is "Unknown frame",
FRAME_ENCODING_ERROR (Decode.cpp:1130-1132). -/
def parseFrameType (type : Nat) : Except Code FrameVariant :=
  match frameVariant type with
  | some v => .ok v
  | none => .error .FRAME_ENCODING_ERROR

/-- `isUnprotectedPacketFrameInvalid`: only PADDING, ACK, CONNECTION_CLOSE, CRYPTO and
PING pass. -/
def isUnprotectedPacketFrameInvalid : FrameVariant → Bool
  | .padding | .readAck | .connectionClose | .readCrypto | .ping => false
  | _ => true

/-- `isZeroRttPacketFrameInvalid` with `isZeroRttPacketSimpleFrameInvalid`. -/
def isZeroRttPacketFrameInvalid : FrameVariant → Bool
  | .readAck | .readCrypto | .readNewToken | .immediateAck | .timestamp => true
  | .handshakeDone | .retireConnectionId | .pathResponse | .ackFrequency => true
  | _ => false

/-- The server rejects the frame in a packet of this protection level. -/
def serverRejects (v : FrameVariant) : PacketType → Bool
  | .initial | .handshake => isUnprotectedPacketFrameInvalid v
  | .zeroRtt => isZeroRttPacketFrameInvalid v
  | .oneRtt => false

/-- The client's check (`isPadding || isAck || isClose || isCrypto || isPing`) on every
packet that is not 1-RTT. -/
def clientRejects (v : FrameVariant) : PacketType → Bool
  | .oneRtt => false
  | _ => !(v == .padding || v == .readAck || v == .connectionClose || v == .readCrypto || v == .ping)

/-- The server on a NEW_TOKEN frame: the packet-type checks reject it outside 1-RTT; the
1-RTT frame switch (`ServerStateMachine.cpp:1587-1861`) has no case for it and falls to
`default: break`. -/
def serverNewToken : PacketType → Except Code Unit
  | .oneRtt => .ok ()
  | p => if serverRejects .readNewToken p then .error .PROTOCOL_VIOLATION else .ok ()

end Quic.Mvfst
