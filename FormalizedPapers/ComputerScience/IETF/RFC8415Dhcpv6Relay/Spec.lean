/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8415Dhcpv6Relay.Prelude

/-!
# DHCPv6 relay messages and relay-agent rules (RFC 8415)

Sources (the RFC texts are not committed; RFC 8415 is `https://www.rfc-editor.org/rfc/rfc8415.txt`, SHA-256 `3a3540c90ef2da48caa5cba627455025ef8cff6d1f988c6d0a83305485e4aa0a`):

* RFC 8415 §7.2 (UDP ports; RFC 9915 §7.2 states the destination-port rule for relay agents
  explicitly), §7.3 (message types), §7.6 (`hopCountLimit`), §8 (client/server message
  format), §9, §9.1, §9.2 (relay agent/server message format), §16 (unknown options are
  ignored), §19, §19.1, §19.1.1, §19.1.2, §19.2, §19.3 (relay agent behavior and the server's
  Relay-reply), §21.1 (option format), §21.10 (Relay Message option), §21.18 (Interface-Id
  option);
* RFC 4291 §2.4 and §2.5.6 and RFC 4193 §3.1 (address types, used for "globally scoped
  unicast address (GUA or ULA)" and link-local).

The spec is executable. What RFC 8415 leaves to the relay agent's configuration (which
addresses belong to the client's link and the receiving interface, whether a link-address
identifies the interface) is a parameter.
-/

namespace Dhcpv6Relay.Spec

open Dhcpv6Relay

/-! ## Constants (§7.2, §7.3, §7.6, §21.10, §21.18) -/

/-- §7.2: clients listen on 546; servers and relay agents on 547. -/
def clientPort : Nat := 546
/-- §7.2: the port servers and relay agents listen on. -/
def agentPort : Nat := 547

/-- §7.3 RELAY-FORW (12). -/
def relayForw : UInt8 := 12
/-- §7.3 RELAY-REPL (13). -/
def relayRepl : UInt8 := 13

/-- §21.10 OPTION_RELAY_MSG (9). -/
def optionRelayMsg : Nat := 9
/-- §21.18 OPTION_INTERFACE_ID (18). -/
def optionInterfaceId : Nat := 18

/-- §7.6 HOP_COUNT_LIMIT, the maximum hop count in a Relay-forward message. RFC 8415 sets it to
8; 32 was the value in RFC 3315 §5.5, which RFC 8415 obsoletes, and RFC 9915 §7.6 keeps 8. The
RFC 8415 §7.6 table row:

```
   | HOP_COUNT_LIMIT | 8                | Max hop count in a           |
   |                 |                  | Relay-forward message        |
```

and RFC 8415 Appendix A ("Summary of Changes"), item 8:

```
   8.   Section 7 ("DHCP Constants") was primarily updated to add
        constants from RFC 4242 and RFC 7083.  Note that the default
        HOP_COUNT_LIMIT value was reduced from 32 to 8.
```
-/
def hopCountLimit : Nat := 8

/-- §9 Figure 3: msg-type, hop-count, link-address and peer-address precede the options. -/
def relayHeaderLen : Nat := 34

/-! ## Addresses (RFC 4291) -/

/-- A link-local address, RFC 4291 §2.5.6 "Link-Local IPv6 Unicast Addresses":

```
   Link-Local addresses are for use on a single link.  Link-Local
   addresses have the following format:

   |   10     |
   |  bits    |         54 bits         |          64 bits           |
   +----------+-------------------------+----------------------------+
   |1111111010|           0             |       interface ID         |
   +----------+-------------------------+----------------------------+
```

So the first eight octets are `fe 80 00 00 00 00 00 00` (the prefix fe80::/64) and the last
eight are the interface ID. §2.4 identifies the link-local type by the ten tag bits alone
(FE80::/10); an address with a nonzero bit among the 54, such as fe80:1::1 or febf::1, has that
type prefix but not this format, and is not accepted. -/
def isLinkLocal (a : Bytes) : Bool :=
  decide (a.length = 16) && decide (a.take 8 = [0xfe, 0x80, 0, 0, 0, 0, 0, 0])

/-- A global unicast address (GUA): RFC 4291 §2.4 calls everything outside the other types
global unicast and notes that IANA assigns it from binary prefix 001; the spec uses that
assigned range, 2000::/3, which leaves out site-local fec0::/10 (deprecated by RFC 3879),
IPv4-mapped and other special forms. -/
def isGua (a : Bytes) : Bool := decide (a.length = 16) && decide ((a.getD 0 0).toNat / 32 = 1)

/-- A unique local address (ULA), RFC 4193 §3.1: fc00::/7. -/
def isUla (a : Bytes) : Bool := decide (a.length = 16) && decide ((a.getD 0 0).toNat / 2 = 0x7e)

/-- "Globally scoped unicast address (i.e., GUA or ULA)" (§19.1.1). -/
def isGlobalUnicast (a : Bytes) : Bool := isGua a || isUla a

/-! ## Message formats (§8, §9, §9.1, §9.2) -/

/-- §9 Figure 3. `linkAddr` and `peerAddr` are the 16 wire octets. -/
structure RelayMsg where
  /-- msg-type. -/
  msgType : UInt8
  /-- hop-count. -/
  hopCount : UInt8
  /-- link-address. -/
  linkAddr : Bytes
  /-- peer-address. -/
  peerAddr : Bytes
  /-- The options field. -/
  options : Bytes
deriving DecidableEq, Repr

/-- Decode Figure 3; defined exactly when the 34-octet header is present. -/
def decodeRelay (bs : Bytes) : Option RelayMsg :=
  if bs.length < relayHeaderLen then none
  else some
    { msgType := bs.getD 0 0, hopCount := bs.getD 1 0, linkAddr := slice bs 2 16,
      peerAddr := slice bs 18 16, options := bs.drop relayHeaderLen }

/-- Encode Figure 3. -/
def encodeRelay (m : RelayMsg) : Bytes :=
  [m.msgType, m.hopCount] ++ m.linkAddr ++ m.peerAddr ++ m.options

/-- The message type: the first octet of every DHCPv6 message (§8, §9). An empty octet string
yields 0; `forwardOk` rejects an empty received message, and `relayReply` an empty Relay
Message, by a separate emptiness check. -/
def msgType (bs : Bytes) : UInt8 := bs.getD 0 0

/-! ## Options (§21.1) -/

/-- An option: a 2-octet code, a 2-octet length, and that many data octets (§21.1). -/
structure Opt where
  /-- option-code. -/
  code : Nat
  /-- option-data; option-len is its length. -/
  data : Bytes
deriving DecidableEq, Repr

/-- Both fields fit their 2-octet encodings. -/
def Opt.WF (o : Opt) : Prop := o.code < 65536 ∧ o.data.length < 65536

/-- §21.1 Figure 12. -/
def encodeOpt (o : Opt) : Bytes := enc16 o.code ++ enc16 o.data.length ++ o.data

/-- §9: options are stored serially with no padding between them. -/
def encodeOpts : List Opt → Bytes
  | [] => []
  | o :: os => encodeOpt o ++ encodeOpts os

/-- The walk with explicit fuel; `walk` supplies enough (each step consumes four octets). -/
def walkAux : Nat → Bytes → Option (List Opt)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, c1 :: c2 :: l1 :: l2 :: rest =>
    match splitExact (be16 l1 l2) rest with
    | some (d, r) => (walkAux n r).map (fun os => ⟨be16 c1 c2, d⟩ :: os)
    | none => none
  | _ + 1, _ => none

/-- The options field read as §9 and §21.1 describe it: options back to back up to the end
of the message. `none` when an option header or its data runs past the end; the RFC does not
name that case, and the spec reads it as a malformed message.

The work is linear in the length of the field: the fuel is that length, counted once, and each
step reads a 4-octet header and, through `splitExact`, that option's data, never the rest of
the field. A field of zero-length options, 4 octets each, takes one step per option. -/
def walk (bs : Bytes) : Option (List Opt) := walkAux (bs.length + 1) bs

/-- The data of every option with code `c`, in order. -/
def optsWith (c : Nat) (os : List Opt) : List Bytes :=
  (os.filter (fun o => decide (o.code = c))).map (·.data)

/-! ## Relaying toward the server (§19, §19.1, §19.1.1, §19.1.2) -/

/-- What a relay agent does with a message received on port 547 (§19, §19.1, §19.2):
a Relay-forward from another agent is handled by §19.1.2, a Relay-reply by §19.2, and every
other type, recognized or not, is relayed as a client message by §19.1.1. -/
inductive Role where
  | fromClient
  | fromRelay
  | relayReply
deriving DecidableEq, Repr

/-- The role a received message plays, by its type octet. -/
def role (msg : Bytes) : Role :=
  if msgType msg = relayForw then .fromRelay
  else if msgType msg = relayRepl then .relayReply
  else .fromClient

/-- §19.1.2:

```
   If the message received by the relay agent is a Relay-forward message
   and the hop-count value in the message is greater than or equal to
   HOP_COUNT_LIMIT, the relay agent discards the received message.
```

So a Relay-forward with hop-count 7 is relayed and one with 8 is discarded. Only a whole §9
header has a hop-count field. -/
def mustDiscard (msg : Bytes) : Bool :=
  match decodeRelay msg with
  | some r => decide (r.msgType = relayForw) && decide (hopCountLimit ≤ r.hopCount.toNat)
  | none => false

/-- What a relay agent knows about the interface a message arrived on. RFC 8415 leaves these
to the relay agent's configuration, so they are parameters. -/
structure Iface where
  /-- GUA or ULA addresses from a prefix assigned to the client's link (§19.1.1). -/
  onLink : Bytes → Bool
  /-- Whether such an address is available to the relay agent (§19.1.1 allows a link-local
  link-address only when it is not). -/
  onLinkAvailable : Bool
  /-- Link-local addresses of the receiving interface (§19.1.1). -/
  linkLocal : Bytes → Bool
  /-- GUA or ULA addresses assigned to the receiving interface (§19.1.2). -/
  global : Bytes → Bool
  /-- Whether the agent can use link-address `a` to find the interface toward the client. -/
  identifies : Bytes → Bool

/-- §19.1, §19.1.1, §19.1.2: does `out` conform as the Relay-forward a relay agent sends
for `msg`, received on interface `ifc` with IPv6 source address `src`?

Checked: `out` is a Relay-forward (§9.1) whose options are well formed and contain exactly
one Relay Message option, holding `msg` verbatim (§19.1, §21.10); peer-address is `src`
(§19.1). For a client message (at least the type octet, §8): hop-count 0; link-address a GUA
or ULA from a prefix assigned to the client's link; when no such address is available, the
agent "may" use a link-local address of the receiving interface (not recommended). That is the
only other value §19.1.1 describes, so it is the only other value accepted; a relay agent that
declines the "may" sends no link-address the RFC describes. An Interface-Id option is required
when link-address does not identify the interface (§19.1.1). For a Relay-forward (a whole §9
header): `msg` is not one that must be discarded; hop-count is the received hop-count plus 1;
link-address 0 when `src` is a GUA or
ULA, otherwise a GUA or ULA assigned to the receiving interface or an Interface-Id option
(§19.1.2). -/
def forwardOk (ifc : Iface) (src msg out : Bytes) : Bool :=
  match decodeRelay out with
  | none => false
  | some r =>
    match walk r.options with
    | none => false
    | some os =>
      let hasIid := !(optsWith optionInterfaceId os).isEmpty
      decide (r.msgType = relayForw) && decide (optsWith optionRelayMsg os = [msg]) &&
        decide (r.peerAddr = src) &&
        match role msg with
        | .fromClient =>
          !msg.isEmpty && decide (r.hopCount.toNat = 0) &&
            ((ifc.onLinkAvailable && isGlobalUnicast r.linkAddr && ifc.onLink r.linkAddr) ||
              (!ifc.onLinkAvailable && isLinkLocal r.linkAddr && ifc.linkLocal r.linkAddr)) &&
            (ifc.identifies r.linkAddr || hasIid)
        | .fromRelay =>
          (decodeRelay msg).isSome && !mustDiscard msg &&
            decide (r.hopCount.toNat = (msg.getD 1 0).toNat + 1) &&
            (if isGlobalUnicast src then decide (r.linkAddr = zeroAddr)
             else (isGlobalUnicast r.linkAddr && ifc.global r.linkAddr) || hasIid)
        | .relayReply => false

/-! ## Relaying toward the client (§19.2, §7.2) -/

/-- The link §19.2 sends on. -/
inductive Link where
  | interfaceId (iid : Bytes)
  | linkAddr (a : Bytes)
  | unspecified
deriving DecidableEq, Repr

/-- What §19.2 delivers. -/
structure Delivery where
  /-- The link to send on. -/
  link : Link
  /-- Destination address. -/
  dstIp : Bytes
  /-- Destination UDP port. -/
  dstPort : Nat
  /-- The message sent. -/
  payload : Bytes
deriving DecidableEq, Repr

/-- Relay-forward and Relay-reply are the relay message types (§7.3). -/
def isRelayType (t : UInt8) : Bool := decide (t = relayForw) || decide (t = relayRepl)

/-- §19.2 on a received Relay-reply. The relayed message is the Relay Message option's data,
unmodified, sent to peer-address; on the link the Interface-Id option identifies, else on
the link of a nonzero link-address. The destination port follows §7.2: relay messages go to
a relay agent (547), client messages to a client (546); RFC 9915 §7.2 states this as a MUST.
`none`: not a Relay-reply, malformed options, not exactly one Relay Message option, or an
empty one (§21.10: it carries a DHCP message, which has at least its type octet). RFC 8415
does not say what a repeated Interface-Id option means; the spec does not relay then. -/
def relayReply (bs : Bytes) : Option Delivery :=
  match decodeRelay bs with
  | none => none
  | some r =>
    if r.msgType = relayRepl then
      match walk r.options with
      | none => none
      | some os =>
        match optsWith optionRelayMsg os, optsWith optionInterfaceId os with
        | [m], iids =>
          let port := if isRelayType (msgType m) then agentPort else clientPort
          if m.isEmpty then none else
          match iids with
          | [] =>
            some ⟨if r.linkAddr = zeroAddr then .unspecified else .linkAddr r.linkAddr,
              r.peerAddr, port, m⟩
          | [iid] => some ⟨.interfaceId iid, r.peerAddr, port, m⟩
          | _ => none
        | _, _ => none
    else none

/-! ## The server's Relay-reply (§19.3, §9.2, §21.18) -/

/-- The Relay-reply a server builds from a decoded Relay-forward `fw`, its walked options
`fwOpts` and the message `reply` (§19.3 with §9.2 and §21.18): hop-count, link-address and
peer-address copied, the Interface-Id options copied (every occurrence: RFC 8415 does not say
what a repeated Interface-Id means, and copying all is the choice here), and a Relay Message
option holding `reply` (one relay on the path). A constructor: `serverReplyFor` checks its
preconditions. -/
def serverReply (fw : RelayMsg) (fwOpts : List Opt) (reply : Bytes) : Bytes :=
  encodeRelay
    { fw with
      msgType := relayRepl
      options := encodeOpts
        (fwOpts.filter (fun o => decide (o.code = optionInterfaceId)) ++
          [⟨optionRelayMsg, reply⟩]) }

/-- §19.3 on received octets: defined when `fwBytes` is a Relay-forward whose options are well
formed and hold exactly one Relay Message option, with a nonempty message (§9.1, §21.10), and
`reply` is a nonempty DHCP message that fits one option (§21.1: under 65536 octets). -/
def serverReplyFor (fwBytes reply : Bytes) : Option Bytes :=
  match decodeRelay fwBytes with
  | none => none
  | some fw =>
    if fw.msgType = relayForw ∧ reply ≠ [] ∧ reply.length < 65536 then
      match walk fw.options with
      | some os =>
        match optsWith optionRelayMsg os with
        | [m] => if m = [] then none else some (serverReply fw os reply)
        | _ => none
      | none => none
    else none

/-! ## Walk lemmas -/

theorem walkAux_fuel (n m : Nat) (bs : Bytes) (hn : bs.length < n) (hm : bs.length < m) :
    walkAux n bs = walkAux m bs := by
  induction n generalizing bs m with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m =>
      match bs, hn, hm with
      | [], _, _ => rfl
      | [_], _, _ => rfl
      | [_, _], _, _ => rfl
      | [_, _, _], _, _ => rfl
      | c1 :: c2 :: l1 :: l2 :: rest, hn, hm =>
        simp only [walkAux]
        cases hs : splitExact (be16 l1 l2) rest with
        | none => rfl
        | some p =>
          obtain ⟨d, r⟩ := p
          obtain ⟨he, -⟩ := splitExact_eq_some _ _ _ _ hs
          have hr : r.length ≤ rest.length := by rw [← he, List.length_append]; omega
          simp only
          rw [ih m r]
          · simp only [List.length_cons] at hn; omega
          · simp only [List.length_cons] at hm; omega

theorem walk_cons (o : Opt) (os : List Opt) (h : o.WF) :
    walk (encodeOpt o ++ encodeOpts os) = (walk (encodeOpts os)).map (o :: ·) := by
  obtain ⟨hc, hl⟩ := h
  simp only [walk, encodeOpt, enc16, List.cons_append, List.nil_append,
    List.length_cons, List.length_append, walkAux]
  rw [be16_enc16 _ hl, be16_enc16 _ hc, splitExact_append]
  simp only
  rw [walkAux_fuel _ ((encodeOpts os).length + 1) _ (by omega) (by omega)]

/-- Encoding then walking returns the options. -/
theorem walk_encodeOpts (os : List Opt) (h : ∀ o ∈ os, o.WF) :
    walk (encodeOpts os) = some os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [encodeOpts]
    rw [walk_cons o os (h o List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem walkAux_sound (n : Nat) (bs : Bytes) (os : List Opt) (hw : walkAux n bs = some os) :
    encodeOpts os = bs ∧ ∀ o ∈ os, o.WF := by
  induction n generalizing bs os with
  | zero => simp [walkAux] at hw
  | succ n ih =>
    match bs, hw with
    | [], hw =>
      simp only [walkAux, Option.some.injEq] at hw
      subst hw; exact ⟨rfl, by simp⟩
    | [_], hw => simp [walkAux] at hw
    | [_, _], hw => simp [walkAux] at hw
    | [_, _, _], hw => simp [walkAux] at hw
    | c1 :: c2 :: l1 :: l2 :: rest, hw =>
      simp only [walkAux] at hw
      cases hs : splitExact (be16 l1 l2) rest with
      | none => simp [hs] at hw
      | some p =>
        obtain ⟨d, r⟩ := p
        obtain ⟨hdr, hlen⟩ := splitExact_eq_some _ _ _ _ hs
        cases hrest : walkAux n r with
        | none => simp [hs, hrest] at hw
        | some os' =>
          simp only [hs, hrest, Option.map_some, Option.some.injEq] at hw
          subst hw
          obtain ⟨he, hwf⟩ := ih _ _ hrest
          refine ⟨?_, ?_⟩
          · simp only [encodeOpts, encodeOpt, he, hlen, enc16_be16, List.cons_append,
              List.nil_append, hdr]
          · intro o ho
            simp only [List.mem_cons] at ho
            rcases ho with rfl | ho
            · exact ⟨be16_lt c1 c2, by rw [hlen]; exact be16_lt l1 l2⟩
            · exact hwf o ho

/-- A walk that succeeds re-encodes to its input, so the spec reads each well-formed
options field in exactly one way. -/
theorem walk_sound (bs : Bytes) (os : List Opt) (hw : walk bs = some os) :
    encodeOpts os = bs ∧ ∀ o ∈ os, o.WF :=
  walkAux_sound _ bs os hw

/-- Figure 3 decoding inverts encoding when both addresses have 16 octets. -/
theorem decodeRelay_encodeRelay (m : RelayMsg) (hl : m.linkAddr.length = 16)
    (hp : m.peerAddr.length = 16) : decodeRelay (encodeRelay m) = some m := by
  obtain ⟨t, h, la, pa, os⟩ := m
  simp only at hl hp
  have h1 : ¬([t, h] ++ la ++ pa ++ os).length < relayHeaderLen := by
    simp only [List.length_append, List.length_cons, List.length_nil, hl, hp, relayHeaderLen]
    omega
  simp only [decodeRelay, encodeRelay, h1, ite_false, slice, Option.some.injEq]
  have e2 : ([t, h] ++ la ++ pa ++ os).drop 2 = la ++ pa ++ os := by simp
  have e18 : ([t, h] ++ la ++ pa ++ os).drop 18 = pa ++ os := by
    rw [show 18 = 2 + 16 by rfl, ← List.drop_drop, e2, List.append_assoc,
      ← hl, List.drop_left]
  have e34 : ([t, h] ++ la ++ pa ++ os).drop relayHeaderLen = os := by
    rw [show relayHeaderLen = 18 + 16 by rfl, ← List.drop_drop, e18, ← hp, List.drop_left]
  have t2 : (la ++ pa ++ os).take 16 = la := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have t18 : (pa ++ os).take 16 = pa := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [e2, e18, e34, t2, t18]
  simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]

/-- A decoded header re-encodes to its input, with 16-octet addresses. -/
theorem encodeRelay_decodeRelay (bs : Bytes) (r : RelayMsg) (h : decodeRelay bs = some r) :
    encodeRelay r = bs ∧ r.linkAddr.length = 16 ∧ r.peerAddr.length = 16 := by
  simp only [decodeRelay, relayHeaderLen] at h
  by_cases hlen : bs.length < 34
  · simp [hlen] at h
  · simp only [hlen, ite_false, Option.some.injEq] at h
    subst h
    match bs, hlen with
    | [], hlen => simp at hlen
    | [_], hlen => simp at hlen
    | a :: b :: rest, hlen =>
      simp only [List.length_cons] at hlen
      refine ⟨?_, ?_, ?_⟩
      · simp only [encodeRelay, slice, List.getD_cons_zero, List.getD_cons_succ,
          List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
          List.append_assoc]
        rw [show rest.drop 32 = (rest.drop 16).drop 16 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
      · simp only [slice, List.drop_succ_cons, List.drop_zero, List.length_take]; omega
      · simp only [slice, List.drop_succ_cons, List.length_take, List.length_drop]; omega

/-- `serverReplyFor` builds the §19.3 Relay-reply: the input decodes to a Relay-forward `fw`
with options `os`, and the output decodes to a Relay-reply with `fw`'s hop-count,
link-address and peer-address whose options are `os`'s Interface-Id options followed by one
Relay Message option holding `reply`. -/
theorem serverReplyFor_sound (fwb reply out : Bytes) (h : serverReplyFor fwb reply = some out) :
    ∃ fw os, decodeRelay fwb = some fw ∧ fw.msgType = relayForw ∧ walk fw.options = some os ∧
      ∃ r, decodeRelay out = some r ∧ r.msgType = relayRepl ∧ r.hopCount = fw.hopCount ∧
        r.linkAddr = fw.linkAddr ∧ r.peerAddr = fw.peerAddr ∧
        walk r.options = some (os.filter (fun o => decide (o.code = optionInterfaceId)) ++
          [⟨optionRelayMsg, reply⟩]) := by
  simp only [serverReplyFor] at h
  split at h
  · simp at h
  · rename_i fw hdec
    split at h
    · rename_i hc
      split at h
      · rename_i os hw
        split at h
        · split at h
          · simp at h
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨_, hl, hp⟩ := encodeRelay_decodeRelay _ _ hdec
            obtain ⟨_, hwf⟩ := walk_sound _ _ hw
            refine ⟨fw, os, hdec, hc.1, hw, _, decodeRelay_encodeRelay _ hl hp, rfl, rfl, rfl, rfl,
              ?_⟩
            apply walk_encodeOpts
            intro o ho
            rcases List.mem_append.mp ho with ho | ho
            · exact hwf o (List.mem_filter.mp ho).1
            · rw [List.mem_singleton] at ho
              subst ho
              exact ⟨show (9 : Nat) < 65536 by decide, hc.2.2⟩
        · simp at h
      · simp at h
    · simp at h

theorem serverReplyFor_long (fwb reply : Bytes) (h : 65536 ≤ reply.length) :
    serverReplyFor fwb reply = none := by
  simp only [serverReplyFor]
  split
  · rfl
  · rename_i fw _
    have hn : ¬(fw.msgType = relayForw ∧ reply ≠ [] ∧ reply.length < 65536) := fun hc => by
      have := hc.2.2
      omega
    rw [ite_eq_right hn]

end Dhcpv6Relay.Spec
