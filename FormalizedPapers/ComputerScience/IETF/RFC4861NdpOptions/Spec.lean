/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4861NdpOptions.Prelude

/-!
# IPv6 Neighbor Discovery options and the option-dependent checks

Sources: RFC 4861 §2.3 (all-nodes multicast address), §4.6 (option format: length in
units of 8 octets including type and length; length 0 means discard the packet),
§4.6.1 (source and target link-layer address), §4.6.4 (MTU), §6.1.1 (router solicitation
validity), §6.2.6 (responding to a router solicitation), §7.1.1 and §7.1.2 (neighbor
solicitation and advertisement validity), §7.2.3-§7.2.5 (the link-layer address a solicitation
or advertisement supplies, and where a solicited advertisement goes; the neighbor-cache update
rules of §7.2.5 are out of scope). The Ethernet link-layer address
option is RFC 2464 §6 (length 1, six octets). IPv6 addresses are 16 octets (RFC 4291 §2). README.md
records each RFC text's URL and SHA-256; the texts are not committed.

ICMPv6 checksum validation and the reachability of the target address are out of scope
(abstracted).
-/

namespace NdpOptions.Spec

open NdpOptions

/-! ## Option format (RFC 4861 §4.6) -/

/-- Source Link-Layer Address. -/
def optSourceLla : UInt8 := 1
/-- Target Link-Layer Address. -/
def optTargetLla : UInt8 := 2
/-- Prefix Information. -/
def optPrefixInfo : UInt8 := 3
/-- Redirected Header. -/
def optRedirected : UInt8 := 4
/-- MTU. -/
def optMtu : UInt8 := 5

/-- One option: its type, its length in units of 8 octets, and the `8 * len - 2` octets
after the type and length octets. -/
structure Opt where
  /-- The option type. -/
  type : UInt8
  /-- The length in units of 8 octets, type and length included. -/
  len : UInt8
  /-- The octets after the type and length. -/
  body : Bytes
deriving DecidableEq, Repr

/-- Option walk with fuel. `none`: an option of length 0 (§4.6: discard the packet), or an
option that does not fit in the message. -/
def walkAux : Nat → Bytes → Option (List Opt)
  | 0, _ => none
  | _ + 1, [] => some []
  | _ + 1, [_] => none
  | n + 1, t :: l :: rest =>
    if l = 0 then none
    else match splitExact (8 * l.toNat - 2) [] rest with
      | some (b, rest') => (walkAux n rest').map (fun os => ⟨t, l, b⟩ :: os)
      | none => none

/-- The options of an ND message: the octets after the fixed part, to the end of the ICMP
message. Each option's octets are split off in one pass (`splitExact`), so the walk is linear in
the options. -/
def walk (bs : Bytes) : Option (List Opt) := walkAux (bs.length + 1) bs

/-- One step of `walkAux`, with the split written out. -/
theorem walkAux_cons_cons (n : Nat) (t l : UInt8) (rest : Bytes) :
    walkAux (n + 1) (t :: l :: rest) =
      if l = 0 then none
      else if 8 * l.toNat - 2 ≤ rest.length then
        (walkAux n (rest.drop (8 * l.toNat - 2))).map
          (fun os => ⟨t, l, rest.take (8 * l.toNat - 2)⟩ :: os)
      else none := by
  simp only [walkAux, splitExact_eq, List.reverse_nil, List.nil_append]
  by_cases h : 8 * l.toNat - 2 ≤ rest.length <;> simp [h]

theorem walkAux_fuel (n m : Nat) (bs : Bytes) (hn : bs.length < n) (hm : bs.length < m) :
    walkAux n bs = walkAux m bs := by
  induction n generalizing bs m with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m =>
      match bs, hn, hm with
      | [], _, _ => simp [walkAux]
      | [_], _, _ => simp [walkAux]
      | t :: l :: rest, hn, hm =>
        simp only [List.length_cons] at hn hm
        rw [walkAux_cons_cons, walkAux_cons_cons]
        rw [ih m (rest.drop (8 * l.toNat - 2)) (by simp [List.length_drop]; omega)
          (by simp [List.length_drop]; omega)]

theorem walk_cons (t l : UInt8) (rest : Bytes) (h0 : l ≠ 0)
    (hfit : 8 * l.toNat - 2 ≤ rest.length) :
    walk (t :: l :: rest) =
      (walk (rest.drop (8 * l.toNat - 2))).map
        (fun os => ⟨t, l, rest.take (8 * l.toNat - 2)⟩ :: os) := by
  simp only [walk, List.length_cons, walkAux_cons_cons, h0, ite_false, hfit, ite_true]
  rw [walkAux_fuel _ ((rest.drop (8 * l.toNat - 2)).length + 1) _
    (by simp [List.length_drop]; omega) (by omega)]

/-- §4.6: a message with a zero-length option is discarded. -/
theorem walk_zero (t : UInt8) (rest : Bytes) : walk (t :: 0 :: rest) = none := by
  simp [walk, walkAux_cons_cons]

/-- §4.6.4: the MTU option has length 1; after the type and length come 16 reserved bits and the
32-bit MTU in network order. `none` for another type or length. -/
def Opt.mtu? (o : Opt) : Option Nat :=
  if o.type = optMtu ∧ o.len = 1 then
    match o.body with
    | [_, _, m0, m1, m2, m3] => some (((m0.toNat * 256 + m1.toNat) * 256 + m2.toNat) * 256 + m3.toNat)
    | _ => none
  else none

/-- RFC 2464 §6: on Ethernet a link-layer address option (Source or Target Link-Layer Address,
type 1 or 2) has length 1 and carries exactly the six-octet address. `none` for any other type,
length or body. -/
def Opt.ethAddr (o : Opt) : Option Bytes :=
  if (o.type = optSourceLla ∨ o.type = optTargetLla) ∧ o.len = 1 ∧ o.body.length = 6 then
    some o.body
  else none

/-- The link-layer addresses carried in options of type `ty`. RFC 4861 does not say which
instance wins when several appear. -/
def lladdrs (ty : UInt8) (os : List Opt) : List Bytes :=
  os.filterMap (fun o => if o.type = ty then o.ethAddr else none)

/-! ## Addresses (RFC 4861 §2.3; RFC 4291 §2.7) -/

/-- `::`. -/
def unspecified : Bytes := List.replicate 16 0

/-- `ff02::1`, the link-local all-nodes multicast address (RFC 4861 §2.3). -/
def allNodes : Bytes := [0xff, 0x02] ++ List.replicate 13 0 ++ [1]

/-- The unspecified address `::`. -/
def isUnspecified (a : Bytes) : Bool := decide (a = unspecified)

/-- An IPv6 address is 16 octets (RFC 4291 §2). -/
def isAddr6 (a : Bytes) : Bool := decide (a.length = 16)

/-- A multicast address (`ff00::/8`, RFC 4291 §2.7): a 16-octet address whose first octet is
`0xff`. -/
def isMulticast (a : Bytes) : Bool := isAddr6 a && decide (a.getD 0 0 = 0xff)

/-- `ff02::1:ffXX:XXXX`. -/
def isSolicitedNode (a : Bytes) : Bool :=
  decide (a.take 13 = [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff]) && decide (a.length = 16)

/-- The 4-bit scope of a multicast address (RFC 4291 §2.7); 1 is interface-local. Meaningful only
for addresses `isMulticast` accepts. -/
def mcastScope (a : Bytes) : Nat := (a.getD 1 0).toNat % 16

/-! ## Neighbor solicitation (RFC 4861 §7.1.1, §7.2.3, §7.2.4) -/

/-- What validation and processing read from a received NS. `body` is the ICMP message
after its 4-octet header: 4 reserved octets, the 16-octet target, then options. -/
structure Ns where
  /-- The IP hop limit. -/
  hopLimit : UInt8
  /-- The ICMP code. -/
  code : UInt8
  /-- The IP source address. -/
  src : Bytes
  /-- The IP destination address. -/
  dst : Bytes
  /-- The ICMP message after its 4-octet header. -/
  body : Bytes
deriving DecidableEq, Repr

/-- The target address. -/
def Ns.target (m : Ns) : Bytes := slice m.body 4 16

/-- The options after the target. -/
def Ns.options (m : Ns) : Bytes := m.body.drop 20

/-- §7.1.1 validity. The ICMP length is the 4-octet header plus `body`, so "24 or more
octets" is `20 ≤ body.length`. Options other than the source link-layer address are
ignored, so only the option walk and the source link-layer address matter. -/
def nsValid (m : Ns) : Bool :=
  isAddr6 m.src && isAddr6 m.dst &&
  decide (m.hopLimit = 255) && decide (m.code = 0) && decide (20 ≤ m.body.length) &&
    !isMulticast m.target &&
    match walk m.options with
    | none => false
    | some os =>
      !isUnspecified m.src ||
        (isSolicitedNode m.dst && !os.any (fun o => decide (o.type = optSourceLla)))

/-- §7.2.4: the advertisement answering a valid solicitation goes to the all-nodes address
with the Solicited flag clear when the source is `::`, else to the source with the flag
set. -/
def naReplyTo (m : Ns) : Bytes × Bool :=
  -- Defined on solicitations that pass `nsValid`, whose addresses are 16 octets.
  if isUnspecified m.src then (allNodes, false) else (m.src, true)

/-- Address provenance for §7.2.3: the (IP, link-layer address) pair a recipient would record
from a solicitation, namely its non-`::` source and an address from a source link-layer
address option. Validity (`nsValid`), target eligibility and the cache update itself are
separate and not part of this predicate. -/
def NsRecords (m : Ns) (ip mac : Bytes) : Prop :=
  !isUnspecified m.src ∧ ip = m.src ∧
    ∃ os, walk m.options = some os ∧ mac ∈ lladdrs optSourceLla os

/-! ## Neighbor advertisement (RFC 4861 §7.1.2, §7.2.5) -/

/-- A received NA: `body` is 4 octets of flags (R, S, O in the high bits), the target, then
options. -/
structure Na where
  /-- The IP hop limit. -/
  hopLimit : UInt8
  /-- The ICMP code. -/
  code : UInt8
  /-- The IP source address. -/
  src : Bytes
  /-- The IP destination address. -/
  dst : Bytes
  /-- The ICMP message after its 4-octet header. -/
  body : Bytes
deriving DecidableEq, Repr

/-- The target address. -/
def Na.target (m : Na) : Bytes := slice m.body 4 16

/-- The options after the target. -/
def Na.options (m : Na) : Bytes := m.body.drop 20

/-- The Solicited flag: bit 30 of the 32-bit flags word. -/
def Na.solicited (m : Na) : Bool := decide (64 ≤ (m.body.getD 0 0).toNat % 128)

/-- §7.1.2 validity. -/
def naValid (m : Na) : Bool :=
  isAddr6 m.src && isAddr6 m.dst &&
  decide (m.hopLimit = 255) && decide (m.code = 0) && decide (20 ≤ m.body.length) &&
    !isMulticast m.target && (!isMulticast m.dst || !m.solicited) &&
    (walk m.options).isSome

/-- §7.2.5: the candidate link-layer address an advertisement supplies is the one in a Target
Link-Layer Address option. What the node then does is not modeled: with no Neighbor Cache entry
for the target the advertisement "SHOULD be silently discarded"; otherwise the existing entry is updated or kept,
depending on its state, the R, S and O flags and `IsRouter`. -/
def NaSupplies (m : Na) (mac : Bytes) : Prop :=
  ∃ os, walk m.options = some os ∧ mac ∈ lladdrs optTargetLla os

/-! ## Router solicitation (RFC 4861 §6.1.1, §6.2.6) -/

/-- §6.1.1: a router solicitation is valid when the hop limit is 255, the code is 0, the
message holds the 4 reserved octets, every option has a non-zero length, and a message from
`::` carries no source link-layer address option. `body` starts at the reserved field. -/
def rsValid (hopLimit code : UInt8) (src body : Bytes) : Bool :=
  isAddr6 src &&
  decide (hopLimit = 255) && decide (code = 0) && decide (4 ≤ body.length) &&
    match walk (body.drop 4) with
    | none => false
    | some os => !isUnspecified src || !os.any (fun o => decide (o.type = optSourceLla))

/-- §6.2.6: the destinations a router may give a solicited advertisement: the all-nodes
address, or, as the router MAY choose, unicast to a non-`::` source. The random delay and
the rate limit on multicast responses are not modeled. -/
def raReplyOk (src dst : Bytes) : Bool :=
  isAddr6 src && (decide (dst = allNodes) || (!isUnspecified src && decide (dst = src)))

end NdpOptions.Spec
