/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Error codes and packet types

RFC 9000 §20.1 transport error codes used in this package. mvfst's
`TransportErrorCode` (`quic/QuicConstants.h:323-339`) gives these names the RFC
values, so the spec and the model share one type. `localInternal` is mvfst's
`LocalErrorCode::INTERNAL_ERROR` (`quic/QuicConstants.h:362-387`, value 0x4000000E),
which closes the connection locally and is not a wire code.
-/

namespace Quic

/-- The RFC 9000 §20.1 transport error codes used here, and mvfst's local INTERNAL_ERROR. -/
inductive Code where
  /-- 0x01 -/
  | INTERNAL_ERROR
  /-- 0x03 -/
  | FLOW_CONTROL_ERROR
  /-- 0x04 -/
  | STREAM_LIMIT_ERROR
  /-- 0x05 -/
  | STREAM_STATE_ERROR
  /-- 0x06 -/
  | FINAL_SIZE_ERROR
  /-- 0x07 -/
  | FRAME_ENCODING_ERROR
  /-- 0x08 -/
  | TRANSPORT_PARAMETER_ERROR
  /-- 0x0a -/
  | PROTOCOL_VIOLATION
  /-- 0x0d -/
  | CRYPTO_BUFFER_EXCEEDED
  /-- mvfst `LocalErrorCode::INTERNAL_ERROR` (not an RFC code). -/
  | localInternal
  deriving DecidableEq, Repr

/-- The packet types that carry frames (§12.4 Table 3 "Pkts": I, H, 0, 1). -/
inductive PacketType where
  | initial
  | handshake
  | zeroRtt
  | oneRtt
  deriving DecidableEq, Repr

end Quic
