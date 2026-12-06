/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4271Bgp.Bytes

/-!
# RFC reference

Executable statements of the formalized clauses. Section numbers refer to
RFC 4271 (BGP-4), RFC 7606 (revised UPDATE error handling), RFC 6793 (four-octet
AS numbers) and RFC 8654 (extended messages). RFC 6286 §2.2 is cited where it
refines a 4271 clause.
-/

namespace Bgp

/-- A NOTIFICATION body (RFC 4271 §4.5): Error Code, Error Subcode, Data. -/
structure Notification where
  /-- Error Code. -/
  code : UInt8
  /-- Error Subcode. -/
  subcode : UInt8
  /-- Data. -/
  data : Bytes
  deriving DecidableEq, Repr

namespace Spec

/-- §4.1: the Marker "MUST be set to all ones". -/
def marker : Bytes := List.replicate 16 0xff

/-- §4.1: Length is "no greater than 4096". RFC 8654 §6 raises the bound to 65535 only
for a receiver that advertised the Extended Message capability (code 6); this
reference is for a receiver that did not (RFC 8654 §4: Bad Message Length). -/
def maxLen : Nat := 4096

/-- §6.1: type-specific Length errors. OPEN below 29 (§4.2), UPDATE below 23 (§4.3),
NOTIFICATION below 21 (§4.5), KEEPALIVE other than 19 (§4.4). -/
def typeLengthBad (t : UInt8) (len : Nat) : Bool :=
  match t.toNat with
  | 1 => len < 29
  | 2 => len < 23
  | 3 => len < 21
  | 4 => len != 19
  | _ => false

/-- §6.1: every NOTIFICATION the RFC permits for the 19-octet header `h`. The RFC does not
order the conditions, so each listed NOTIFICATION conforms; `[]` means no header error.
`known` is the set of recognized types (§4.1 defines 1-4). -/
def headerErrors (known : UInt8 → Bool) (h : Bytes) : List Notification :=
  let len := be16 (h.getD 16 0) (h.getD 17 0)
  let t := h.getD 18 0
  (if h.take 16 = marker then [] else [⟨1, 1, []⟩]) ++
  (if len < 19 ∨ maxLen < len ∨ typeLengthBad t len = true then [⟨1, 2, enc16 len⟩] else []) ++
  (if known t then [] else [⟨1, 3, [t]⟩])

/-- §6.2: the Unsupported Version Number NOTIFICATION for a receiver supporting only
version 4: "The Data field is a 2-octet unsigned integer, which indicates the largest,
locally-supported version number less than the version the remote BGP peer bid ... or
... the smallest, locally-supported version number." -/
def unsupportedVersion : Notification := ⟨2, 1, enc16 4⟩

/-- §4.2, §6.2: "An implementation MUST reject Hold Time values of one or two seconds." -/
def holdTimeRejected (hold : Nat) : Bool := hold == 1 || hold == 2

/-- RFC 6286 §2.2, which updates §6.2 for speakers with AS-wide unique identifiers: "If
the BGP Identifier field of the OPEN message is zero, or if it is the same as the BGP
Identifier of the local BGP speaker and the message is from an internal peer, then the
Error Subcode is set to Bad BGP Identifier". -/
def badBgpId (localId : Nat) (internal : Bool) (id : Nat) : Bool :=
  id == 0 || (internal && id == localId)

/-- §4.1: "the value of the Length field MUST always be the smallest value required, given
the rest of the message". A complete OPEN `m` is padded when it is longer than its 29
fixed octets plus `Opt Parm Len`. -/
def openPadded (m : Bytes) : Bool := 29 + (m.getD 28 0).toNat < m.length

/-- §4.2: the Optional Parameters field of a complete OPEN `m` is the `Opt Parm Len`
octets after octet 29, all inside the message. `none` when they do not fit. -/
def optionalParameters (m : Bytes) : Option Bytes :=
  let n := (m.getD 28 0).toNat
  if 29 + n ≤ m.length then some ((m.drop 29).take n) else none

/-- RFC 6793 §4.1: a NEW speaker "MUST use the AS number encoded in the Capability Value
field ... in lieu of the My Autonomous System field". -/
def peerAs (myAs : Nat) (as4Capability : Option Nat) : Nat := as4Capability.getD myAs

/-- §4.5: "Message Length = 21 + Data Length", so the data of a complete NOTIFICATION `m`
is its octets after the 21st. -/
def notificationData (m : Bytes) : Bytes := m.drop 21

/-- The Error Subcodes in use for Error Codes 1 and 3: those §4.5 lists (with Verified erratum
4493, which adds subcode 0 "Unspecific"), without UPDATE subcode 7, which §4.5 lists as
"[Deprecated - see Appendix A]". Other codes are not listed. -/
def nonDeprecatedSubcode (code sub : UInt8) : Bool :=
  match code.toNat with
  | 1 => sub.toNat ≤ 3
  | 3 => sub.toNat ≤ 11 && sub.toNat != 7
  | _ => false

/-- §4.3, §6.3; RFC 7606 §5.3: the NLRI (or Withdrawn Routes) field as `<length, prefix>`
pairs. `width` is the address width in octets, 4 for IPv4 and 16 for IPv6. A prefix
longer than `8 * width` bits, or one that runs past the field, makes the field
syntactically incorrect (`none`). The `Nat` argument bounds the recursion: fuel that runs out
before the field ends gives `none`, and the field's length in octets is always enough. -/
def nlri (width : Nat) : Nat → Bytes → Option (List Prefix)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, len :: rest =>
    if 8 * width < len.toNat || (rest.take (prefixOctets len.toNat)).length < prefixOctets len.toNat then none
    else (nlri width fuel (rest.drop (prefixOctets len.toNat))).map
      (prefixOf width len.toNat (rest.take (prefixOctets len.toNat)) :: ·)

/-- Required Optional and Transitive bits (mask 0xC0) of recognized attributes: §4.3
and §5 for codes 1-7 (well-known: Optional 0, Transitive 1; MULTI_EXIT_DISC optional
non-transitive; AGGREGATOR optional transitive), RFC 1997 (8), RFC 4456 (9, 10),
RFC 4760 (14, 15), RFC 4360 (16), RFC 7752 (29), RFC 8092 (32). -/
def requiredFlags (code : UInt8) : Option UInt8 :=
  match code.toNat with
  | 1 | 2 | 3 | 5 | 6 => some 0x40
  | 4 | 9 | 10 | 14 | 15 | 29 => some 0x80
  | 7 | 8 | 16 | 32 => some 0xc0
  | _ => none

/-- RFC 7606 §2 error-handling approaches, plus §3 (g)'s "discard every occurrence
other than the first" and acceptance. -/
inductive Approach where
  | accept
  | sessionReset (subcode : UInt8)
  | treatAsWithdraw
  | attributeDiscard
  | discardRepeats
  deriving DecidableEq, Repr

/-- UPDATE malformations covered by this package. Each is the only error (§3 (h)) in an
UPDATE from an internal peer (RFC 7606 §7.5, §7.9 and §7.10 discard some attributes from
external peers). For the treat-as-withdraw and attribute-discard rows, the UPDATE also
announces IPv4 NLRI in its NLRI field, and its Withdrawn Routes and NLRI fields parse
(§3 (j), §5.2). The session-reset rows need no NLRI context: `totalLengthTooLarge` (§3 (b);
the fields cannot be located), `unrecognizedWellKnown` (§6.3, not revised),
`duplicateMpReach` (§3 (g); an UPDATE announcing IPv6 in two MP_REACH_NLRI attributes)
and `nlriPrefixTooLong` (the NLRI field itself is syntactically incorrect, §5.3, so §3 (j)
requires session reset). `flagsConflict` is an Optional or Transitive bit conflict on
ORIGIN, `aggregatorFlags` the same on AGGREGATOR (§3 (f)). `duplicateAttribute` repeats
ORIGIN. Other contexts are not formalized. -/
inductive Malformation where
  | totalLengthTooLarge
  | attributeOverrun
  | flagsConflict
  | aggregatorFlags
  | originLength
  | originValue
  | asPathZeroSegment
  | asPathBadSegmentType
  | nextHopLength
  | medLength
  | localPrefLength
  | atomicAggregateLength
  | aggregatorLength
  | communitiesEmpty
  | communitiesLength
  | clusterListEmpty
  | extCommunitiesEmpty
  | missingWellKnown
  | unrecognizedWellKnown
  | duplicateAttribute
  | duplicateMpReach
  | nlriPrefixTooLong
  deriving DecidableEq, Repr

/-- RFC 4271 §6.3 (with erratum 1633): the Error Subcode the base specification requires;
`none` where §6.3 does not name a condition. For a NEXT_HOP length other than 4 and for
malformed optional list attributes, §6.3's length rule (subcode 5) and a more specific rule
(8 for NEXT_HOP syntax, 9 for optional attributes) both apply; this column records 5 for
NEXT_HOP and 9 for the lists, and either subcode satisfies the RFC. -/
def rfc4271Subcode : Malformation → Option UInt8
  | .totalLengthTooLarge => some 1
  | .attributeOverrun => none
  | .flagsConflict | .aggregatorFlags => some 4
  | .originLength | .nextHopLength | .medLength | .localPrefLength
  | .atomicAggregateLength | .aggregatorLength => some 5
  | .originValue => some 6
  | .asPathZeroSegment | .asPathBadSegmentType => some 11
  | .communitiesEmpty | .communitiesLength | .clusterListEmpty | .extCommunitiesEmpty => some 9
  | .missingWellKnown => some 3
  | .unrecognizedWellKnown => some 2
  | .duplicateAttribute | .duplicateMpReach => some 1
  | .nlriPrefixTooLong => some 10

/-- RFC 7606: the approach each malformation requires, in the context `Malformation`
states for it. -/
def rfc7606 : Malformation → Approach
  | .totalLengthTooLarge => .sessionReset 1                -- §3 (b)
  | .attributeOverrun => .treatAsWithdraw                  -- §4
  | .flagsConflict => .treatAsWithdraw                     -- §3 (c), (e)
  | .aggregatorFlags => .attributeDiscard                  -- §3 (c), (f)
  | .originLength | .originValue => .treatAsWithdraw      -- §7.1
  | .asPathZeroSegment | .asPathBadSegmentType => .treatAsWithdraw  -- §7.2
  | .nextHopLength => .treatAsWithdraw                     -- §7.3
  | .medLength => .treatAsWithdraw                         -- §7.4
  | .localPrefLength => .treatAsWithdraw                   -- §7.5
  | .atomicAggregateLength => .attributeDiscard            -- §7.6
  | .aggregatorLength => .attributeDiscard                 -- §7.7
  | .communitiesEmpty | .communitiesLength => .treatAsWithdraw  -- §7.8, §4
  | .clusterListEmpty => .treatAsWithdraw                  -- §7.10, §4
  | .extCommunitiesEmpty => .treatAsWithdraw               -- §7.14, §4
  | .missingWellKnown => .treatAsWithdraw                  -- §3 (d)
  | .unrecognizedWellKnown => .sessionReset 2              -- §6.3, not revised
  | .duplicateAttribute => .discardRepeats                 -- §3 (g)
  | .duplicateMpReach => .sessionReset 1                   -- §3 (g)
  | .nlriPrefixTooLong => .sessionReset 10                 -- §3 (j), §5.3

end Spec
end Bgp
