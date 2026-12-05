/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 7845 §5.1: the identification header ("OpusHead")

Fields: magic "OpusHead"; version; output channel count C (MUST NOT be zero);
pre-skip; input sample rate; output gain; channel mapping family; for families other
than 0 a channel mapping table: stream count N ≥ 1, coupled count M ≤ N, N + M ≤ 255,
and C indices, each below N + M or 255 (§5.1.1). Family 0 allows C ∈ {1, 2} with no
table, family 1 allows 1…8, family 255 allows 1…255; RFC 8486 §3.3 allows family 2 for
C = (1 + n)² + 2j with n = 0…14 and j = 0 or 1, with the family-1 table format.

Interpretation choices, kept explicit:
- Versions above 15 are rejected (§5.1 item 2: SHOULD assume incompatible).
- Data after the table is accepted when the version's minor field exceeds 1 (§5.1:
  MUST NOT treat as invalid) and rejected for versions 0 and 1, which the RFC leaves
  open; libopusfile makes the same choice.
- Families 3…254 are rejected. For family 3 (a demixing matrix in the table) this
  departs from a MUST: RFC 8486 §3 says such a stream MUST be interpreted as Ambisonics;
  rejecting it does not misinterpret it, but does not support it either. For the other
  reserved families RFC 7845 §5.1.1.4 says they SHOULD be treated as family 255.
- The output gain is kept as its raw unsigned 16-bit value; its Q7.8 sign is not
  modeled.
-/

namespace OggOpus

/-- "OpusHead". -/
def opusHeadMagic : List UInt8 := [0x4F, 0x70, 0x75, 0x73, 0x48, 0x65, 0x61, 0x64]

/-- RFC 8486 §3.3 channel counts. The RFC states them for families 2 and 3; this spec
applies them to family 2 and rejects family 3. -/
def ambisonicsChannelCount (c : Nat) : Bool :=
  (List.range 15).any fun n => decide (c = (n + 1) ^ 2 ∨ c = (n + 1) ^ 2 + 2)

/-- The channel counts each supported family allows. -/
def familyAllows (family c : Nat) : Bool :=
  match family with
  | 0 => decide (c = 1 ∨ c = 2)
  | 1 => decide (1 ≤ c ∧ c ≤ 8)
  | 2 => ambisonicsChannelCount c
  | 255 => decide (1 ≤ c)
  | _ => false

/-- The decoded identification header. -/
structure IdHeader where
  /-- The version octet. -/
  version : Nat
  /-- The output channel count C. -/
  channels : Nat
  /-- The pre-skip, in 48 kHz samples. -/
  preSkip : Nat
  /-- The input sample rate in Hz (informational). -/
  inputSampleRate : Nat
  /-- The output gain, as its raw unsigned 16-bit value. -/
  outputGain : Nat
  /-- The channel mapping family. -/
  family : Nat
  /-- The stream count N (1 for family 0). -/
  streams : Nat
  /-- The coupled stream count M (C - 1 for family 0). -/
  coupled : Nat
  /-- The channel mapping (the identity for family 0). -/
  mapping : List Nat
  deriving DecidableEq, Repr

/-- §5.1.1 channel mapping table for `c` output channels: `(N, M, indices, rest)`. -/
def parseMappingTable (c : Nat) : List UInt8 → Option (Nat × Nat × List Nat × List UInt8)
  | n :: m :: rest =>
    if 1 ≤ n.toNat ∧ m.toNat ≤ n.toNat ∧ n.toNat + m.toNat ≤ 255 ∧ c ≤ rest.length ∧
        (rest.take c).all (fun i => decide (i.toNat < n.toNat + m.toNat ∨ i.toNat = 255)) then
      some (n.toNat, m.toNat, (rest.take c).map UInt8.toNat, rest.drop c)
    else none
  | _ => none

/-- Trailing data after the fields this version defines (see the module note). -/
def trailingAllowed (version : Nat) (extra : List UInt8) : Bool :=
  decide (extra = [] ∨ 2 ≤ version)

/-- RFC 7845 §5.1: the identification header packet `pkt`. -/
def parseIdHeader (pkt : List UInt8) : Option IdHeader :=
  let version := (pkt.getD 8 0).toNat
  let c := (pkt.getD 9 0).toNat
  let family := (pkt.getD 18 0).toNat
  let fixed : IdHeader :=
    { version, channels := c,
      preSkip := (pkt.getD 10 0).toNat + 256 * (pkt.getD 11 0).toNat,
      inputSampleRate := (pkt.getD 12 0).toNat + 256 * (pkt.getD 13 0).toNat +
        65536 * (pkt.getD 14 0).toNat + 16777216 * (pkt.getD 15 0).toNat,
      outputGain := (pkt.getD 16 0).toNat + 256 * (pkt.getD 17 0).toNat,
      family, streams := 1, coupled := c - 1, mapping := (List.range c) }
  if pkt.length < 19 ∨ pkt.take 8 ≠ opusHeadMagic ∨ 15 < version ∨ c = 0 ∨
      familyAllows family c = false then none
  else if family = 0 then
    if trailingAllowed version (pkt.drop 19) then some fixed else none
  else
    match parseMappingTable c (pkt.drop 19) with
    | none => none
    | some (n, m, idx, extra) =>
      if trailingAllowed version extra then some { fixed with streams := n, coupled := m, mapping := idx }
      else none

end OggOpus
