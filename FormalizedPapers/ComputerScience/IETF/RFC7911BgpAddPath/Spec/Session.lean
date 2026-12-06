/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7911BgpAddPath.Bytes

/-!
# Session-level rules: ADD-PATH negotiation, MP next hops, four-octet AS, message size

Executable reading of the clauses this development covers:

* RFC 7911 §4-§5: the ADD-PATH capability and when Path Identifiers are used;
* RFC 4760 §3 with RFC 2545 §3 and RFC 8950 §3, and RFC 7606 §5.3 and §7.11: the length
  of the MP_REACH_NLRI next hop and the minimum attribute lengths;
* RFC 6793 §3, §4.1, §4.2.3 and §6: the My Autonomous System field, AS4_PATH between
  NEW speakers, and AS path reconstruction from an OLD speaker's update for paths of
  AS_SEQUENCE segments;
* RFC 8654 §4-§5: the maximum message length;
* RFC 4271 §4.2, §4.4, §8.2.2 and §10: Hold Time negotiation and timeout, the KEEPALIVE
  rate limit, and the default KEEPALIVE jitter.
-/

namespace Bgp2.Spec

/-! ## ADD-PATH (RFC 7911 §4, §5) -/

/-- One ADD-PATH tuple: AFI, SAFI and the Send/Receive value. -/
abbrev AddPathTuple := Nat × Nat × Nat

/-- RFC 7911 §4: Send/Receive 1 "able to receive", 2 "able to send", 3 both. -/
def canReceive (sr : Nat) : Bool := sr == 1 || sr == 3

/-- RFC 7911 §4. -/
def canSend (sr : Nat) : Bool := sr == 2 || sr == 3

/-- The Send/Receive value a speaker advertised for `(afi, safi)`. RFC 7911 §4 requires
all AFI/SAFIs in one capability instance and does not say which of two tuples for the
same AFI/SAFI counts; this reading takes the first, as RFC 8277 §2.1 does for its own
capability ("all but the first MUST be ignored"). -/
def advertised (tuples : List AddPathTuple) (afi safi : Nat) : Option Nat :=
  (tuples.find? fun t => t.1 == afi && t.2.1 == safi).map (·.2.2)

/-- RFC 7911 §5: the sender may send Path Identifiers for `(afi, safi)` only if it
advertised Send/Receive 2 or 3 and received 1 or 3 from its peer; then it "MUST ... use
the extended NLRI encodings", and "the peer SHALL act accordingly". -/
def pathIdsFlow (sender receiver : List AddPathTuple) (afi safi : Nat) : Bool :=
  match advertised sender afi safi, advertised receiver afi safi with
  | some s, some r => canSend s && canReceive r
  | _, _ => false

/-! ## MP_REACH_NLRI and MP_UNREACH_NLRI (RFC 4760, RFC 2545, RFC 8950, RFC 7606) -/

/-- Next-hop lengths expected for an AFI with SAFI 1 (unicast), 2 (multicast) or 4
(labeled unicast). RFC 4760 §3 leaves the format to the address family: an IPv4 address
(4 octets) for AFI 1; RFC 2545 §3: 16, or 32 with a link-local address, for AFI 2; RFC 8950
§3: 16 or 32 for AFI 1 when the Extended Next Hop Encoding capability is in use for that
AFI/SAFI (`extNh`). RFC 7606 §7.11: any other length is malformed and needs "session reset"
or "AFI/SAFI disable". Other SAFIs, among them the VPN SAFIs 128 and 129 with the 24- or
48-octet next hops of RFC 8950 §3, are outside this function (`false`). -/
def nextHopLenOk (afi safi : Nat) (extNh : Bool) (len : Nat) : Bool :=
  if ¬ (safi = 1 ∨ safi = 2 ∨ safi = 4) then false
  else if afi = 1 then len == 4 || (extNh && (len == 16 || len == 32))
  else if afi = 2 then len == 16 || len == 32
  else false

/-- RFC 7606 §5.3: "the length of the MP_UNREACH_NLRI attribute is less than 3, or the
length of the MP_REACH_NLRI attribute is less than 5" makes the attribute incorrect. -/
def mpTooShort (reach : Bool) (len : Nat) : Bool := if reach then len < 5 else len < 3

/-! ## Four-octet AS numbers (RFC 6793) -/

/-- RFC 6793 §9: AS_TRANS. -/
def asTrans : Nat := 23456

/-- RFC 6793 §3: AS_TRANS "is also placed in the My Autonomous System field of the OPEN
message originated by a NEW BGP speaker, if and only if the speaker does not have a
(globally unique) two-octet AS number". The Spec reads "has a two-octet AS number" as "its
AS number is mappable", that is below 65536 (§3: a four-octet AS number with the two
high-order octets zero "is said to be mappable to a two-octet AS number"); whether the
number is globally unique is a matter of assignment, not of the protocol. -/
def myAsField (localAs : Nat) : Nat := if localAs < 65536 then localAs else asTrans

/-- RFC 6793 §4.1 and §6: AS4_PATH (17) and AS4_AGGREGATOR (18) "MUST NOT be carried in
an UPDATE message between NEW BGP speakers"; a NEW speaker that receives one from another
NEW speaker "MUST discard the path attribute and continue processing". -/
def discardedFromNewSpeaker (code : Nat) : Bool := code == 17 || code == 18

/-- RFC 6793 §4.2.3, for paths of AS_SEQUENCE segments only (each list is the AS numbers
in order): if AS_PATH has fewer AS numbers than AS4_PATH, AS4_PATH is ignored; otherwise
the path is the leading AS numbers of AS_PATH followed by AS4_PATH, with as many AS
numbers as AS_PATH. -/
def reconstruct (asPath as4Path : List Nat) : List Nat :=
  if asPath.length < as4Path.length then asPath
  else asPath.take (asPath.length - as4Path.length) ++ as4Path

/-! ## Message length (RFC 8654) -/

/-- RFC 8654 §4-§6 and RFC 4271 §4.4: the largest message a receiver accepts. A KEEPALIVE
(type 4) is exactly the 19-octet header (RFC 4271 §4.4), which RFC 8654 does not change. A
receiver that did not advertise the Extended Message Capability (code 6) "MUST NOT accept a
BGP Extended Message" and answers one with Bad Message Length; one that did accepts up to
65535 octets, except for OPEN (type 1), which stays at 4096. -/
def maxMessageLength (msgType : Nat) (receiverAdvertised : Bool) : Nat :=
  if msgType = 4 then 19 else if receiverAdvertised && msgType != 1 then 65535 else 4096

/-- RFC 8654 §4: "A BGP speaker MAY send BGP Extended Messages to a peer only if the BGP
Extended Message Capability was received from that peer." -/
def maySendExtended (receivedFromPeer : Bool) : Bool := receivedFromPeer

/-! ## Hold Time and KEEPALIVE (RFC 4271 §4.2, §4.4, §10) -/

/-- RFC 4271 §4.2: Hold Time is a 2-octet field, and "Hold Time MUST be either zero or at
least three seconds". -/
def holdTimeValid (hold : Nat) : Bool := hold < 65536 && (hold == 0 || 3 ≤ hold)

/-- RFC 4271 §4.2: "BGP MUST calculate the value of the Hold Timer by using the smaller
of its configured Hold Time and the Hold Time received in the OPEN message." -/
def negotiatedHold (configured received : Nat) : Nat := min configured received

/-- RFC 4271 §8.2.2: on a valid OPEN the speaker "sets the HoldTimer according to the
negotiated value (see Section 4.2)", and in Established it "restarts its HoldTimer" on
KEEPALIVE and UPDATE. The time to expiry in milliseconds. -/
def holdTimeoutMs (hold : Nat) : Nat := hold * 1000

/-- RFC 4271 §10: the suggested default jitter multiplies the timer's base value "by a
random factor, which is uniformly distributed in the range from 0.75 to 1.0"; "The range
of the jitter's random value MAY be configurable". Whether an interval (milliseconds) lies
in the default range for a base value: the range only, since a predicate on one interval
cannot express that the factor is uniformly distributed. -/
def keepaliveJitterInRange (baseMs intervalMs : Nat) : Bool :=
  3 * baseMs ≤ 4 * intervalMs && intervalMs ≤ baseMs

/-- RFC 4271 §4.4: "If the negotiated Hold Time interval is zero, then periodic
KEEPALIVE messages MUST NOT be sent", and "KEEPALIVE messages MUST NOT be sent more
frequently than one per second". An interval in milliseconds. -/
def keepaliveIntervalOk (hold intervalMs : Nat) : Bool := hold != 0 && 1000 ≤ intervalMs

end Bgp2.Spec
