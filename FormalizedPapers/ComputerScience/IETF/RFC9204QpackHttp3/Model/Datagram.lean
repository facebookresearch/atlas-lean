/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/session/HQSession.cpp` and `proxygen/lib/transport/ConnectUDPUtils.cpp` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Varint

/-!
# Proxygen's HTTP/3 Datagram and CONNECT-UDP payload handling

The Quarter Stream ID step of `HQSession::onDatagramsAvailable` (HQSession.cpp:3613-3626, with
`kMaxQuarterStreamId` at :47) and `prependContextId`/`stripContextId` (ConnectUDPUtils.cpp:86-123).
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Model

/-- `onDatagramsAvailable`: a failed decode or a value above `kMaxQuarterStreamId` drops the
connection with HTTP_GENERAL_PROTOCOL_ERROR; otherwise the stream ID is the value times 4 and the
varint is trimmed. -/
def h3Datagram (bs : List UInt8) : Except H3Error (Nat × List UInt8) :=
  match decodeQuicInteger bs 8 with
  | none => .error .generalProtocolError
  | some (q, n) =>
    if q.toNat > 2 ^ 60 - 1 then .error .generalProtocolError else .ok (q.toNat * 4, bs.drop n)

/-- `stripContextId`: `none` for an empty datagram, an undecodable varint or a nonzero Context
ID; otherwise the octets after the varint. -/
def stripContextId (bs : List UInt8) : Option (List UInt8) :=
  if bs = [] then none
  else
    match decodeQuicInteger bs 8 with
    | none => none
    | some (c, n) => if c ≠ 0 then none else some (bs.drop n)

/-- `prependContextId`: one octet, the varint 0. -/
def prependContextId (p : List UInt8) : List UInt8 := 0x00 :: p

end Model

end ProxygenH3
