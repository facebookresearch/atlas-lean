/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.Frames

/-!
# RFC 9000 §4: flow control and final size

The receiver's per-stream state is the largest offset received (§19.10: "the largest
received offset of data") and the final size once known (§4.5). The connection's count
is the sum of the per-stream largest offsets (§4.1: "the sum of the largest received
offsets on all streams"; §19.9).

- §4.1, §19.9, §19.10: data past the largest MAX_STREAM_DATA or MAX_DATA value sent
  MUST be FLOW_CONTROL_ERROR.
- §4.5: a change of a known final size, and data at or beyond the final size, SHOULD be
  FINAL_SIZE_ERROR. The final size counts against connection flow control (MUST).
- §4.1: a sender MUST ignore MAX_DATA and MAX_STREAM_DATA frames that do not increase
  the limit.

When a frame breaks both a final size and a flow control rule, either code is allowed:
§11 lets an endpoint use any applicable error code. The SHOULD-level FINAL_SIZE_ERROR is
modeled as the recommended error.
A STREAM frame with no data and no FIN carries no data and changes nothing.
-/

namespace Quic.Spec

/-- The receiving part of a stream, for flow control (§4.5). -/
structure RecvState where
  /-- The largest received offset: one past the last byte received. -/
  largest : Nat
  /-- The final size, once known. -/
  finalSize : Option Nat
  deriving DecidableEq, Repr

/-- The clause-named errors a frame triggers, or none (§11's generic substitutes are not
listed). -/
def errorsOf (finalSizeErr flowControlErr : Bool) : List Code :=
  (if finalSizeErr then [Code.FINAL_SIZE_ERROR] else []) ++
    (if flowControlErr then [Code.FLOW_CONTROL_ERROR] else [])

/-- Receipt of `len` bytes at `offset` with FIN `fin` on a stream whose receiver has sent
`maxStreamData` for it, with connection count `connSum` and `maxData` sent: the new
stream state and count, or the clause-named codes (§11 substitutes excluded). -/
def receiveStream (s : RecvState) (connSum maxStreamData maxData offset len : Nat) (fin : Bool) :
    Except (List Code) (RecvState × Nat) :=
  if len = 0 ∧ fin = false then .ok (s, connSum)
  else
    let e := offset + len
    let finalSizeErr : Bool := match s.finalSize with
      | some f => (fin && e ≠ f) || (!fin && e > f)
      | none => fin && s.largest > e
    let largest := max s.largest e
    let connSum' := connSum + (largest - s.largest)
    let flowControlErr : Bool := e > maxStreamData || connSum' > maxData
    if finalSizeErr || flowControlErr then .error (errorsOf finalSizeErr flowControlErr)
    else .ok (⟨largest, if fin then some e else s.finalSize⟩, connSum')

/-- Receipt of RESET_STREAM with Final Size `finalSize` (§4.5, §19.4). -/
def receiveReset (s : RecvState) (connSum maxStreamData maxData finalSize : Nat) :
    Except (List Code) (RecvState × Nat) :=
  let finalSizeErr : Bool := (match s.finalSize with
      | some f => f ≠ finalSize
      | none => false) || s.largest > finalSize
  let connSum' := connSum + (finalSize - s.largest)
  let flowControlErr : Bool := finalSize > maxStreamData || connSum' > maxData
  if finalSizeErr || flowControlErr then .error (errorsOf finalSizeErr flowControlErr)
  else .ok (⟨finalSize, some finalSize⟩, connSum')

/-- §4.1: the limit after receiving a MAX_DATA or MAX_STREAM_DATA value. -/
def updateLimit (limit received : Nat) : Nat := max limit received

end Quic.Spec
