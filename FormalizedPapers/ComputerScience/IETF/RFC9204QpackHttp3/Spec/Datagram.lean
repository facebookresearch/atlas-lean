/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Frame

/-!
# HTTP/3 Datagrams and UDP proxying payloads (RFC 9297 §2.1, RFC 9298 §4-5)
-/

set_option autoImplicit false

namespace ProxygenH3

/-- What a UDP proxy does with an HTTP Datagram payload (RFC 9298 §5). -/
inductive UdpVerdict where
  | payload (p : List UInt8) | drop | abort
  deriving DecidableEq, Repr

namespace Spec

/-- RFC 9297 §2.1: an HTTP/3 Datagram starts with the Quarter Stream ID; a payload too short to
hold it, or a value above `2^60 - 1`, is H3_DATAGRAM_ERROR. The result is the request stream ID
and the HTTP Datagram Payload. -/
def h3Datagram (bs : List UInt8) : Except H3Error (Nat × List UInt8) :=
  match varint bs with
  | none => .error .datagramError
  | some (q, n) => if q > 2 ^ 60 - 1 then .error .datagramError else .ok (4 * q, bs.drop n)

/-- RFC 9298 §4-5: a UDP Proxying payload starts with a Context ID; ID 0 carries a UDP payload,
and one longer than 65527 octets aborts the stream; an unknown ID is dropped (or briefly
buffered). A payload too short for a Context ID cannot be a UDP payload; this reading drops it. -/
def udpPayload (bs : List UInt8) : UdpVerdict :=
  match varint bs with
  | none => .drop
  | some (c, n) => if c ≠ 0 then .drop else if (bs.drop n).length > 65527 then .abort else .payload (bs.drop n)

end Spec

end ProxygenH3
