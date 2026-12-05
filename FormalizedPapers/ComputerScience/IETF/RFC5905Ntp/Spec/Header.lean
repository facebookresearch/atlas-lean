/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Basic

/-!
# RFC 5905 §7.3 packet header and §7.4 kiss-o'-death

Figure 8 lays out the 48-octet header. Integer fields are unsigned in network byte
order (§6 numbers bits big-endian); `poll` and `precision` are 8-bit two's-complement
exponents, kept here as their raw octets. Timestamps are 64-bit (32.32); root delay is a
signed and root dispersion an unsigned 32-bit short format (16.16), both kept here as
their raw 32-bit words.
-/

namespace Ntp.Spec

/-- The header fields of RFC 5905 §7.3, Figure 8. -/
structure Header where
  /-- LI, the leap indicator (2 bits). -/
  leap : Nat
  /-- VN, the version number (3 bits). -/
  version : Nat
  /-- Mode (3 bits). -/
  mode : Nat
  /-- Stratum (8 bits). -/
  stratum : Nat
  /-- Poll, log2 seconds (8 bits). -/
  poll : Nat
  /-- Precision, log2 seconds (8 bits, two's complement on the wire). -/
  precision : Nat
  /-- Root Delay, 32-bit short format. -/
  rootDelay : Nat
  /-- Root Dispersion, 32-bit short format. -/
  rootDispersion : Nat
  /-- Reference ID (32 bits). -/
  refId : Nat
  /-- Reference Timestamp, 64-bit format. -/
  refTs : Nat
  /-- Origin Timestamp, 64-bit format. -/
  orgTs : Nat
  /-- Receive Timestamp, 64-bit format. -/
  recTs : Nat
  /-- Transmit Timestamp, 64-bit format. -/
  xmtTs : Nat
  deriving DecidableEq, Repr

/-- Field widths of Figure 8: LI 2 bits, VN and Mode 3, octets, 32-bit and 64-bit words. -/
def Header.WellFormed (h : Header) : Prop :=
  h.leap < 4 ∧ h.version < 8 ∧ h.mode < 8 ∧ h.stratum < 256 ∧ h.poll < 256 ∧
  h.precision < 256 ∧ h.rootDelay < 2 ^ 32 ∧ h.rootDispersion < 2 ^ 32 ∧
  h.refId < 2 ^ 32 ∧ h.refTs < 2 ^ 64 ∧ h.orgTs < 2 ^ 64 ∧ h.recTs < 2 ^ 64 ∧
  h.xmtTs < 2 ^ 64

/-- Figure 8 on the wire: LI, VN and Mode share the first octet, high bits first. -/
def Header.encode (h : Header) : List UInt8 :=
  [UInt8.ofNat (h.leap * 64 + h.version * 8 + h.mode), UInt8.ofNat h.stratum,
    UInt8.ofNat h.poll, UInt8.ofNat h.precision] ++
  beBytes 4 h.rootDelay ++ beBytes 4 h.rootDispersion ++ beBytes 4 h.refId ++
  beBytes 8 h.refTs ++ beBytes 8 h.orgTs ++ beBytes 8 h.recTs ++ beBytes 8 h.xmtTs

/-- Octets `[i, i + n)` of `b` as a big-endian integer. -/
def field (b : List UInt8) (i n : Nat) : Nat := beNat ((b.drop i).take n)

/-- The header carried by the first 48 octets; a shorter datagram has none. -/
def decodeHeader (b : List UInt8) : Option Header :=
  if b.length < 48 then none
  else some
    { leap := field b 0 1 / 64, version := field b 0 1 / 8 % 8, mode := field b 0 1 % 8,
      stratum := field b 1 1, poll := field b 2 1, precision := field b 3 1,
      rootDelay := field b 4 4, rootDispersion := field b 8 4, refId := field b 12 4,
      refTs := field b 16 8, orgTs := field b 24 8, recTs := field b 32 8,
      xmtTs := field b 40 8 }

/-- §7.3 Figure 10: mode 3 is client. -/
def modeClient : Nat := 3
/-- §7.3 Figure 10: mode 4 is server. -/
def modeServer : Nat := 4

/-- Octet `i` of a 32-bit Reference ID, 0 first on the wire. -/
def refOctet (r i : Nat) : Nat := r / 256 ^ (3 - i) % 256

/-- §7.4 kiss-o'-death: stratum 0 ("unspecified or invalid") with a kiss code in the
Reference ID, a four-octet ASCII string, left-justified and zero-filled: read here as one
to four nonzero ASCII octets (0x01 to 0x7F) followed by zero octets. `kissNTSN` is one. -/
def Header.IsKoD (h : Header) : Prop :=
  h.stratum = 0 ∧ h.refId < 2 ^ 32 ∧
    ∃ k, k < 5 ∧ 1 ≤ k ∧ ∀ i, i < 4 →
      (i < k → 1 ≤ refOctet h.refId i ∧ refOctet h.refId i ≤ 0x7F) ∧
        (k ≤ i → refOctet h.refId i = 0)

/-- Decidability of the predicate above, scoped to its namespace. -/
scoped instance (h : Header) : Decidable h.IsKoD := by unfold Header.IsKoD; infer_instance

/-- RFC 8915 §5.7: the kiss code "NTSN" (NTS negative-acknowledgment) as a reference ID. -/
def kissNTSN : Nat := beNat [0x4E, 0x54, 0x53, 0x4E]

end Ntp.Spec
