/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Prelude

/-!
# RTP fixed header, header extension and padding (RFC 3550 §5.1, §5.3.1, Appendix A.1)

`parse` locates the parts of one RTP packet: CSRC list, optional header extension,
payload and padding. It rejects exactly the packets whose stated lengths do not fit,
whose version is not 2, or whose padding count is not a valid count (§5.1: at least one
octet, since the count includes itself, and the padding must lie after the header).
-/

namespace Rtp.Spec

/-- §5.1 `V`: the two high bits of octet 0. -/
def version (b : List UInt8) : Nat := byteAt b 0 / 64
/-- §5.1 `P`. -/
def padding (b : List UInt8) : Bool := byteAt b 0 / 32 % 2 == 1
/-- §5.1 `X`. -/
def extension (b : List UInt8) : Bool := byteAt b 0 / 16 % 2 == 1
/-- §5.1 `CC`. -/
def csrcCount (b : List UInt8) : Nat := byteAt b 0 % 16
/-- §5.1 `M`. -/
def marker (b : List UInt8) : Bool := byteAt b 1 / 128 == 1
/-- §5.1 `PT`. -/
def payloadType (b : List UInt8) : Nat := byteAt b 1 % 128
/-- §5.1 sequence number. -/
def seqNum (b : List UInt8) : Nat := be16 b 2
/-- §5.1 timestamp. -/
def timestamp (b : List UInt8) : Nat := be32 b 4
/-- §5.1 SSRC. -/
def ssrc (b : List UInt8) : Nat := be32 b 8

/-- Offsets of an accepted packet; every range lies inside the packet. -/
structure Layout where
  /-- `12 + 4 * CC`: end of the CSRC list. -/
  csrcEnd : Nat
  /-- §5.3.1 header extension: (defined-by-profile value, data offset, data octets). -/
  ext : Option (Nat × Nat × Nat)
  /-- End of the header (CSRC list and any extension): offset of the first payload octet. -/
  payloadStart : Nat
  /-- Payload octets, padding excluded. -/
  payloadLen : Nat
  /-- Padding octets including the count octet; 0 when `P` is clear. -/
  padLen : Nat
  deriving DecidableEq, Repr

/-- Why `parse` rejects a packet: shorter than the fixed header, version not 2, CSRC list,
extension header or extension data past the end, or an invalid padding count. -/
inductive Reject
  | short | version | csrc | extHeader | extData | padding
  deriving DecidableEq, Repr

/-- Header extension (§5.3.1) and end of the header: the extension's 16-bit length
counts 32-bit words after its 4-octet header, so zero is valid. -/
def headerPart (b : List UInt8) : Except Reject (Option (Nat × Nat × Nat) × Nat) :=
  let csrcEnd := 12 + 4 * csrcCount b
  if b.length < csrcEnd then .error .csrc
  else if extension b then
    if b.length < csrcEnd + 4 then .error .extHeader
    else
      let dataLen := 4 * be16 b (csrcEnd + 2)
      if b.length < csrcEnd + 4 + dataLen then .error .extData
      else .ok (some (be16 b csrcEnd, csrcEnd + 4, dataLen), csrcEnd + 4 + dataLen)
  else .ok (none, csrcEnd)

/-- RFC 3550 §5.1/§5.3.1 framing: the CSRC list and the extension must fit, and with `P`
set the last octet counts the padding octets including itself, so it is at least 1 and
the padding lies after the header. A padding-only packet (empty payload) is accepted, as
§5.1 allows; Appendix A.1's stricter suggested check is `a1Valid`. -/
def parse (b : List UInt8) : Except Reject Layout :=
  if b.length < 12 then .error .short
  else if version b ≠ 2 then .error .version
  else match headerPart b with
    | .error e => .error e
    | .ok (ext, hdrEnd) =>
      if padding b then
        let pad := byteAt b (b.length - 1)
        if pad = 0 ∨ b.length < hdrEnd + pad then .error .padding
        else .ok ⟨12 + 4 * csrcCount b, ext, hdrEnd, b.length - hdrEnd - pad, pad⟩
      else .ok ⟨12 + 4 * csrcCount b, ext, hdrEnd, b.length - hdrEnd, 0⟩

/-- Appendix A.1's weak validity checks: version 2; with `P` set, a valid padding count,
which §5.1 makes at least 1 and A.1 requires "less than the total packet length minus the
header size"; with `X` set, an extension that fits (`headerPart`). (Payload-type and
payload-length checks need profile knowledge and are not modeled.) -/
def a1Valid (b : List UInt8) : Bool :=
  match headerPart b with
  | .error _ => false
  | .ok (_, hdrEnd) =>
    decide (12 ≤ b.length) && version b == 2 &&
      (!padding b || decide (1 ≤ byteAt b (b.length - 1) ∧ byteAt b (b.length - 1) < b.length - hdrEnd))

end Rtp.Spec
