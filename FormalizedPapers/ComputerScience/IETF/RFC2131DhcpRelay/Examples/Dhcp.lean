/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC2131DhcpRelay.Dhcp.Spec

/-! RFC examples and boundaries for the DHCPv4 spec. -/

namespace DhcpRelay.Examples.Dhcp

open DhcpRelay DhcpRelay.Dhcp.Spec

/-- A DISCOVER's options: message type, parameter request list, maximum size 1500, END,
then PAD fill, which the walk ignores (RFC 2132 §3.2). -/
example : walk [53, 1, 1, 55, 4, 1, 3, 6, 15, 57, 2, 5, 220, 255, 0, 0, 0] =
    .ok [.tlv 53 [1], .tlv 55 [1, 3, 6, 15], .tlv 57 [5, 220], .stop] true := by decide +kernel

/-- PAD before options is skipped (RFC 2132 §3.1). -/
example : walk [0, 0, 53, 1, 3, 255] = .ok [.pad, .pad, .tlv 53 [3], .stop] true := by decide +kernel

/-- A tagged item whose length runs past the end is malformed. -/
example : walk [53, 1, 1, 12, 5, 0x61] = .malformed [.tlv 53 [1]] := by decide +kernel

/-- A tagged item missing its length octet is malformed. -/
example : walk [53, 1, 1, 12] = .malformed [.tlv 53 [1]] := by decide +kernel

/-- A length that exactly reaches the end is fine; END is then missing. -/
example : walk [53, 1, 1, 12, 2, 0x61, 0x62] =
    .ok [.tlv 53 [1], .tlv 12 [0x61, 0x62]] false := by decide +kernel

/-- A zero-length tagged item. -/
example : walk [12, 0, 255] = .ok [.tlv 12 [], .stop] true := by decide +kernel

/-- Option 57: 576 is the minimum legal value (RFC 2132 §9.10); 1500 decodes as 1500;
a one-octet option has no value. -/
example : maxMsgSize [.tlv 57 [2, 64]] = some 576 := by decide +kernel
example : maxMsgSize [.tlv 57 [5, 220]] = some 1500 := by decide +kernel
example : maxMsgSize [.tlv 57 [2]] = none := by decide +kernel
example : maxMsgSize [.tlv 53 [1], .tlv 57 [2, 64], .tlv 57 [5, 220]] = some 576 := by decide +kernel

/-- RFC 3046 §2.0: one Agent Circuit ID sub-option holding 10.0.0.1. -/
example : (circuitIdOption [10, 0, 0, 1]).map Item.encode = some [82, 6, 1, 4, 10, 0, 0, 1] := by
  decide +kernel

/-- The Circuit ID fits the one-octet option length up to 253 octets (option length 255). -/
example : ((circuitIdOption (List.replicate 253 7)).map fun i => i.encode.take 3) =
      some [82, 255, 1] ∧
    circuitIdOption (List.replicate 254 7) = none := by decide +kernel

/-- The magic cookie (RFC 2131 §3) after a 236-octet fixed part. -/
example : hasMagicCookie (List.replicate 236 0 ++ [99, 130, 83, 99, 255]) = true := by decide +kernel
example : hasMagicCookie (List.replicate 236 0 ++ [99, 130, 83, 98, 255]) = false := by decide +kernel

/-- The fixed part needs 236 octets. -/
example : decodeHeader (List.replicate 235 0) = none := by decide +kernel
example : (decodeHeader (List.replicate 236 0)).isSome = true := by decide +kernel

/-- BROADCAST is the leftmost bit of `flags`. -/
example : broadcastBit [0x80, 0] = true := by decide +kernel
example : broadcastBit [0x7f, 0xff] = false := by decide +kernel

/-- The source address of a client's first BOOTREQUEST: `0.0.0.0` (RFC 1542 §4.1). -/
def cliSrc : Bytes := zero4

/-- An agent configuration used by the examples: requests arrive on the interface 10.0.0.1/24, the
agent's other interface is 192.168.1.1/24, and it knows no other networks. -/
def cfg : RelayCfg :=
  { relayAddr := [10, 0, 0, 1], ifaceAddrs := [⟨[10, 0, 0, 1], 24⟩],
    localAddrs := [⟨[10, 0, 0, 1], 24⟩, ⟨[192, 168, 1, 1], 24⟩], otherNets := [],
    hopsThreshold := 16, trusted := false }

/-- A request's options without option 82: a DISCOVER's message type and END. -/
def noAgent : List Item := [.tlv 53 [1], .stop]

/-- A request's options already carrying option 82, added by a downstream element. -/
def withAgent : List Item := [.tlv 53 [1], .tlv 82 [1, 1, 9], .stop]

/-- RFC 1542 §4.1.1: hops 16 is relayed, 17 is not. -/
example : requestVerdict cfg cliSrc 16 zero4 false noAgent true = .forward [10, 0, 0, 1] 17 true := by decide +kernel
example : requestVerdict cfg cliSrc 17 zero4 false noAgent true = .discard := by decide +kernel

/-- RFC 3046 §2.1: when the option would not fit, forward without it. -/
example : requestVerdict cfg cliSrc 0 zero4 false noAgent false = .forward [10, 0, 0, 1] 1 false := by decide +kernel

/-- RFC 3046 §2.1: on a trusted circuit an existing agent option is kept and none added. -/
example : requestVerdict { cfg with trusted := true } cliSrc 0 zero4 false withAgent true =
    .forward [10, 0, 0, 1] 1 false := by decide +kernel

/-- RFC 3046 §2.1.1: a `giaddr` spoofing the agent's own address is discarded. -/
example : requestVerdict cfg cliSrc 1 [10, 0, 0, 1] false noAgent true = .discard := by decide +kernel

/-- The server address in the reply examples. -/
def srv : Bytes := [192, 0, 2, 10]

/-- A BOOTREPLY header with the given `giaddr`, `yiaddr` and `flags`, for the Ethernet client
02:00:00:00:00:01. -/
def reply (giaddr yiaddr flags : Bytes) : Header :=
  ⟨2, 1, 6, 0, [0, 0, 0, 1], [0, 0], flags, zero4, yiaddr, zero4, giaddr,
    [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0, List.replicate 64 0, List.replicate 128 0⟩

/-- The server's options in the reply examples, with the echoed agent option. -/
def srvOpts : List Item := [.tlv 53 [2], .tlv 54 [192, 0, 2, 10], .tlv 82 [1, 1, 7], .stop]

/-- RFC 1542 §4.1.2: a reply with BROADCAST set goes to the limited broadcast address and the client
network's link-layer broadcast address, here Ethernet's; without BROADCAST it goes to `yiaddr` and
`chaddr`. Both go to BOOTPC (68), keep `giaddr`, and lose option 82 (RFC 3046 §2.1). -/
example : replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0x80, 0]) srvOpts =
      .relay ⟨bcast4, bcastMac, 68, [10, 0, 0, 1]⟩ [.tlv 53 [2], .tlv 54 [192, 0, 2, 10], .stop] ∧
    replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0, 0]) srvOpts =
      .relay ⟨[10, 0, 0, 7], [2, 0, 0, 0, 0, 1], 68, [10, 0, 0, 1]⟩
        [.tlv 53 [2], .tlv 54 [192, 0, 2, 10], .stop] := by decide +kernel

/-- RFC 3046 §2.1: the relay removes option 82 from a reply and keeps the rest in order. -/
example : replyOptions [.tlv 53 [2], .tlv 82 [1, 4, 10, 0, 0, 1], .tlv 54 [10, 0, 0, 2], .stop] =
    [.tlv 53 [2], .tlv 54 [10, 0, 0, 2], .stop] := by decide +kernel

/- A 65,536-octet run of 32,768 zero-length tagged items walks in one linear pass (evaluated,
not kernel-checked). -/
#guard (walk ((List.range 32768).flatMap fun _ => [12, 0])).items.length = 32768

/-- RFC 3046 §2.1: a request or reply protected by IPsec AH or ESP that passes every check is not
relayed (relaying would change its `hops`, `giaddr`, UDP port or options), and the same packets
unprotected are forwarded. An unusable relay address still gives a discard. -/
example : requestVerdict cfg cliSrc 0 zero4 true noAgent true = .notRelayed ∧
    requestVerdict cfg cliSrc 3 [172, 16, 0, 1] true noAgent true = .notRelayed ∧
    requestVerdict cfg cliSrc 3 [172, 16, 0, 1] false noAgent true = .forward [172, 16, 0, 1] 4 false ∧
    requestVerdict { cfg with relayAddr := bcast4 } cliSrc 0 zero4 true noAgent true = .discard ∧
    replyVerdict cfg bcastMac srv true (reply [10, 0, 0, 1] [10, 0, 0, 7] [0x80, 0]) srvOpts =
      .notRelayed ∧
    replyVerdict cfg bcastMac srv true (reply [10, 0, 0, 1] [10, 0, 0, 7] [0, 0])
      [.tlv 53 [2], .stop] = .notRelayed := by decide +kernel

/-- RFC 1542 §4.1.1: the relay never fills `giaddr` with a broadcast (or zero) address, nor with an
address that is not on the receiving interface, and a `giaddr` that is not four octets is
discarded. -/
example : requestVerdict { cfg with relayAddr := bcast4 } cliSrc 0 zero4 false noAgent true = .discard ∧
    requestVerdict { cfg with relayAddr := zero4 } cliSrc 0 zero4 false noAgent true = .discard ∧
    requestVerdict { cfg with relayAddr := [10, 0, 0, 255], ifaceAddrs := [⟨[10, 0, 0, 255], 24⟩] }
      cliSrc 0 zero4 false noAgent true = .discard ∧
    requestVerdict { cfg with relayAddr := [10, 0, 0, 2] } cliSrc 0 zero4 false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [0, 0, 0] false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [10, 0, 0, 9, 0] false noAgent true = .discard := by decide +kernel

/-- The agent option of the examples: an Agent Circuit ID of one octet. -/
def circuitIdItem : Item := .tlv 82 [1, 1, 7]

/-- RFC 3046 §2.1: the agent option is last, before END when END is present; a BOOTP options
field without END ends with the agent option. Only an option-82 item counts. -/
example : AgentLast (.ok [.tlv 53 [1], .tlv 82 [1, 1, 7], .stop] true) (.tlv 82 [1, 1, 7]) ∧
    AgentLast (.ok [.tlv 53 [1], .tlv 82 [1, 1, 7]] false) (.tlv 82 [1, 1, 7]) ∧
    ¬ AgentLast (.ok [.tlv 82 [1, 1, 7], .tlv 53 [1], .stop] true) (.tlv 53 [1]) :=
  ⟨⟨by decide, [.tlv 53 [1]], by decide, rfl, .inl rfl⟩, ⟨by decide, [.tlv 53 [1]], by decide, rfl, .inr rfl⟩,
    fun h => absurd h.1 (by decide)⟩

/-- `AgentLast` rejects a second option 82 before the agent's. -/
example : ¬ AgentLast (.ok [.tlv 82 [1, 1, 9], .tlv 82 [1, 1, 7], .stop] true) (.tlv 82 [1, 1, 7]) := by
  rintro ⟨-, pre, -, hn, hw | hw⟩
  · have h := (List.append_inj' (s₁ := [Item.tlv 82 [1, 1, 9]]) (Walk.ok.inj hw).1 rfl).1
    subst h
    exact absurd hn (by decide)
  · exact absurd (Walk.ok.inj hw).2 (by decide)

/-- RFC 3046 §2.1: whether option 82 is present is read from the request's options. A request that
already carries it is discarded on an untrusted circuit; on a trusted circuit it is forwarded with
its options unchanged, so no second option 82 is added (`forwardOptions_present`). -/
example : requestVerdict cfg cliSrc 0 zero4 false withAgent true = .discard ∧
    requestVerdict { cfg with trusted := true } cliSrc 0 zero4 false withAgent true =
      .forward [10, 0, 0, 1] 1 false ∧
    forwardOptions circuitIdItem withAgent
      (requestVerdict { cfg with trusted := true } cliSrc 0 zero4 false withAgent true) =
      some withAgent ∧
    forwardOptions circuitIdItem noAgent (requestVerdict cfg cliSrc 0 zero4 false noAgent true) =
      some [.tlv 53 [1], .tlv 82 [1, 1, 7], .stop] := by decide +kernel

/-- RFC 3046 §2.1: a request forwarded with the agent option gets it as the last option, before END,
or at the end of a BOOTP options field without END; a request forwarded without it (a reforwarded
request, RFC 3046 §2.1.1) keeps its options; a request that is not forwarded has none. -/
example : forwardOptions (.tlv 82 [1, 1, 7]) [.tlv 53 [1], .stop] (.forward [10, 0, 0, 1] 1 true) =
      some [.tlv 53 [1], .tlv 82 [1, 1, 7], .stop] ∧
    forwardOptions (.tlv 82 [1, 1, 7]) [.tlv 53 [1]] (.forward [10, 0, 0, 1] 1 true) =
      some [.tlv 53 [1], .tlv 82 [1, 1, 7]] ∧
    forwardOptions (.tlv 82 [1, 1, 7]) [.tlv 53 [1], .stop] (.forward [172, 16, 0, 1] 1 false) =
      some [.tlv 53 [1], .stop] ∧
    forwardOptions (.tlv 82 [1, 1, 7]) [.tlv 53 [1], .stop] .notRelayed = none := by decide +kernel

/-- The options of the DISCOVER walked above. -/
def discoverOpts : List Item := [.tlv 53 [1], .tlv 55 [1, 3, 6, 15], .tlv 57 [5, 220], .stop]

/-- The DISCOVER walked above, forwarded by `requestVerdict` with the agent option, carries the
agent option last, before END (`forwardOptions_agentLast`). -/
example : ∃ os, forwardOptions circuitIdItem discoverOpts
      (requestVerdict cfg cliSrc 0 zero4 false discoverOpts true) = some os ∧
    AgentLast (.ok os true) circuitIdItem :=
  forwardOptions_agentLast (by decide) (bs := [53, 1, 1, 55, 4, 1, 3, 6, 15, 57, 2, 5, 220, 255, 0, 0, 0])
    (by decide +kernel) (g' := [10, 0, 0, 1]) (n := 1) (by decide +kernel)

/-- The discard rules apply to IPsec-protected packets too: option 82 on an untrusted circuit
with a zero `giaddr`, the agent's own `giaddr`, and the hop limit (RFC 3046 §2.1, §2.1.1;
RFC 1542 §4.1.1). -/
example : requestVerdict cfg cliSrc 0 zero4 true withAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [10, 0, 0, 1] true noAgent true = .discard ∧
    requestVerdict cfg cliSrc 17 [10, 0, 0, 7] true noAgent true = .discard := by decide +kernel

/-- Two interfaces: a request that arrived on 10.0.0.1's interface must not carry the other
interface's address 192.168.1.1 as `giaddr`, though 192.168.1.1 is still the agent's own for the
reforwarding check. A reforwarded request with a broadcast `giaddr` is discarded. -/
example : requestVerdict { cfg with relayAddr := [192, 168, 1, 1] } cliSrc 0 zero4 false noAgent true =
      .discard ∧
    requestVerdict cfg cliSrc 0 [192, 168, 1, 1] false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 bcast4 false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [10, 0, 0, 255] false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [172, 16, 0, 1] false noAgent true = .forward [172, 16, 0, 1] 1 false := by
  decide +kernel

/-- RFC 3046 §2.1.1: only a valid nonzero `giaddr` is reforwarded: multicast, loopback, network
0, reserved addresses and the directed broadcast of a known remote network are discarded. -/
example : requestVerdict cfg cliSrc 0 [224, 0, 0, 1] false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [127, 0, 0, 1] false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [0, 1, 2, 3] false noAgent true = .discard ∧
    requestVerdict cfg cliSrc 0 [240, 0, 0, 1] false noAgent true = .discard ∧
    requestVerdict { cfg with otherNets := [⟨[172, 16, 0, 0], 16⟩] } cliSrc 0
      [172, 16, 255, 255] false noAgent true = .discard := by decide +kernel

/-- RFC 1542 §4.1 with RFC 1812 §5.3.7: a BOOTREQUEST from `0.0.0.0` or a unicast source is
accepted; from a multicast, loopback, network-0 or reserved source it is discarded. A BOOTREPLY
from `0.0.0.0` is discarded. -/
example : requestVerdict cfg [10, 0, 0, 7] 0 zero4 false noAgent true = .forward [10, 0, 0, 1] 1 true ∧
    requestVerdict cfg [224, 0, 0, 5] 0 zero4 false noAgent true = .discard ∧
    requestVerdict cfg [127, 0, 0, 1] 0 zero4 false noAgent true = .discard ∧
    requestVerdict cfg [0, 0, 0, 9] 0 zero4 false noAgent true = .discard ∧
    requestVerdict cfg bcast4 0 zero4 false noAgent true = .discard ∧
    sourceOk cfg bootReply zero4 = false ∧ sourceOk cfg bootRequest zero4 = true := by decide +kernel

/-- A known directed broadcast is not a legal source (RFC 1812 §5.3.7), for requests and replies,
and a multicast address is not a usable relay address even if configured on the interface. -/
example : requestVerdict cfg [10, 0, 0, 255] 0 zero4 false noAgent true = .discard ∧
    replyVerdict cfg bcastMac [10, 0, 0, 255] false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0x80, 0])
      srvOpts = .discard ∧
    requestVerdict { cfg with relayAddr := [224, 0, 0, 1], ifaceAddrs := [⟨[224, 0, 0, 1], 24⟩] }
      cliSrc 0 zero4 false noAgent true = .discard := by decide +kernel

/-- Host number zero (RFC 1812 §4.2.2.11): 10.0.0.0 passes the address-only check `unicast4` but
is the network address of 10.0.0.0/24, so it is not a legal source of a request or a reply, not a
valid reforwarded `giaddr`, and not a usable relay address even if configured on the interface. The
same holds for a known remote network, 172.16.0.0/16, whose other addresses stay valid. -/
example : unicast4 [10, 0, 0, 0] = true ∧ validUnicast cfg [10, 0, 0, 0] = false ∧
    requestVerdict cfg [10, 0, 0, 0] 0 zero4 false noAgent true = .discard ∧
    replyVerdict cfg bcastMac [10, 0, 0, 0] false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0x80, 0])
      srvOpts = .discard ∧
    requestVerdict cfg cliSrc 0 [10, 0, 0, 0] false noAgent true = .discard ∧
    requestVerdict { cfg with relayAddr := [10, 0, 0, 0], ifaceAddrs := [⟨[10, 0, 0, 0], 24⟩] }
      cliSrc 0 zero4 false noAgent true = .discard ∧
    requestVerdict { cfg with otherNets := [⟨[172, 16, 0, 0], 16⟩] } cliSrc 0
      [172, 16, 0, 0] false noAgent true = .discard ∧
    requestVerdict { cfg with otherNets := [⟨[172, 16, 0, 0], 16⟩] } cliSrc 0
      [172, 16, 0, 1] false noAgent true = .forward [172, 16, 0, 1] 1 false := by decide +kernel

/-- RFC 1542 §4.1.2: a reply whose `giaddr` is the directed broadcast 10.0.0.255 or the network
address 10.0.0.0 of the agent's own 10.0.0.0/24 is discarded even when the configuration lists that
value among the agent's own addresses. -/
example : replyVerdict { cfg with localAddrs := cfg.localAddrs ++ [⟨[10, 0, 0, 255], 24⟩] } bcastMac
      srv false (reply [10, 0, 0, 255] [10, 0, 0, 7] [0x80, 0]) srvOpts = .discard ∧
    replyVerdict { cfg with localAddrs := cfg.localAddrs ++ [⟨[10, 0, 0, 0], 24⟩] } bcastMac
      srv false (reply [10, 0, 0, 0] [10, 0, 0, 7] [0x80, 0]) srvOpts = .discard ∧
    replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 9] [10, 0, 0, 7] [0x80, 0]) srvOpts =
      .discard := by decide +kernel

/-- RFC 1542 §4.1.2: unicast delivery needs a unicast `yiaddr`; a reply without BROADCAST whose
`yiaddr` is multicast, zero, or the directed broadcast or network address of the client's network is
discarded. With BROADCAST set, `yiaddr` is not a destination: a DHCPNAK (`yiaddr` 0, RFC 2131
§4.3.2) is broadcast. -/
example : replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [224, 0, 0, 1] [0, 0]) srvOpts =
      .discard ∧
    replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] zero4 [0, 0]) srvOpts = .discard ∧
    replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 255] [0, 0]) srvOpts =
      .discard ∧
    replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 0] [0, 0]) srvOpts =
      .discard ∧
    replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] zero4 [0x80, 0]) [.tlv 53 [6], .stop] =
      .relay ⟨bcast4, bcastMac, 68, [10, 0, 0, 1]⟩ [.tlv 53 [6], .stop] := by decide +kernel

/-- RFC 2131 §4.1 and RFC 1542 §4.1.2: unicast delivery goes to the first `hlen` octets of the
16-octet `chaddr`. A reply without BROADCAST whose `hlen` is 0 or 17 names no client hardware address
and is discarded; `hlen` 16 uses the whole field, and with BROADCAST set `hlen` 0 is no obstacle. -/
example : clientHwAddr (reply [10, 0, 0, 1] [10, 0, 0, 7] [0, 0]) = some [2, 0, 0, 0, 0, 1] ∧
    replyVerdict cfg bcastMac srv false { reply [10, 0, 0, 1] [10, 0, 0, 7] [0, 0] with hlen := 0 }
      srvOpts = .discard ∧
    replyVerdict cfg bcastMac srv false { reply [10, 0, 0, 1] [10, 0, 0, 7] [0, 0] with hlen := 17 }
      srvOpts = .discard ∧
    replyVerdict cfg bcastMac srv false { reply [10, 0, 0, 1] [10, 0, 0, 7] [0, 0] with hlen := 16 }
      srvOpts = .relay ⟨[10, 0, 0, 7], [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0, 68, [10, 0, 0, 1]⟩
        [.tlv 53 [2], .tlv 54 [192, 0, 2, 10], .stop] ∧
    replyVerdict cfg bcastMac srv false { reply [10, 0, 0, 1] [10, 0, 0, 7] [0x80, 0] with hlen := 0 }
      srvOpts = .relay ⟨bcast4, bcastMac, 68, [10, 0, 0, 1]⟩
        [.tlv 53 [2], .tlv 54 [192, 0, 2, 10], .stop] := by decide +kernel

/-- RFC 1812 §4.2.2.11 also rules out a network prefix of 0 or -1 or of fewer than two bits. On an
own network 10.0.0.1/1 (one prefix bit, 0) or 192.0.0.1/2 (prefix bits 11), the agent's address is
not a usable relay address, and a source on the own network 200.0.0.1/2 (prefix bits 11) is not
legal; on 64.0.0.1/2 (prefix bits 01) the address is valid. -/
example : requestVerdict { cfg with ifaceAddrs := [⟨[10, 0, 0, 1], 1⟩] } cliSrc 0 zero4 false noAgent true =
      .discard ∧
    requestVerdict { cfg with relayAddr := [192, 0, 0, 1], ifaceAddrs := [⟨[192, 0, 0, 1], 2⟩] } cliSrc 0
      zero4 false noAgent true = .discard ∧
    requestVerdict { cfg with localAddrs := cfg.localAddrs ++ [⟨[200, 0, 0, 1], 2⟩] } [200, 0, 0, 5] 0
      zero4 false noAgent true = .discard ∧
    validUnicast { cfg with localAddrs := [⟨[64, 0, 0, 1], 2⟩] } [64, 0, 0, 1] = true := by decide +kernel

/-- A prefix length above 32 counts as 32 everywhere, and `Cidr4.prefixOk` needs a four-octet
address: 255.255.255.255/33 has the all-ones prefix of /32, 10.0.0.1/33 is 10.0.0.1/32, and a
one-octet address is malformed. -/
example : Cidr4.prefixOk ⟨[255, 255, 255, 255], 33⟩ = false ∧
    Cidr4.prefixOk ⟨[255, 255, 255, 255], 32⟩ = false ∧
    Cidr4.prefixOk ⟨[10, 0, 0, 1], 33⟩ = Cidr4.prefixOk ⟨[10, 0, 0, 1], 32⟩ ∧
    Cidr4.prefixOk ⟨[255], 32⟩ = false ∧
    validUnicast { cfg with otherNets := [⟨[172, 16, 0, 9], 33⟩] } [172, 16, 0, 9] = false := by
  decide +kernel

/-- RFC 3046 §2.0: a valid agent option is code 82 with 2 to 255 octets of SubOpt/Length/Value
tuples ("A sub-option length may be zero"), not terminated with a sub-option of code 255. An empty
option, a lone octet, a final sub-option 255, a truncated sub-option, an oversized option and another
code (such as 52, Option Overload, which the agent never adds) are invalid. -/
example : agentOk (.tlv 82 [1, 1, 7]) = true ∧ agentOk (.tlv 82 [1, 0, 2, 2, 9, 9]) = true ∧
    agentOk (.tlv 82 []) = false ∧ agentOk (.tlv 82 [1]) = false ∧
    agentOk (.tlv 82 [1, 0, 255, 0]) = false ∧ agentOk (.tlv 82 [255, 1, 7]) = false ∧
    agentOk (.tlv 82 [1, 5, 0]) = false ∧
    agentOk (.tlv 82 (1 :: 254 :: List.replicate 254 0)) = false ∧
    agentOk (.tlv 52 [1, 1, 7]) = false := by decide +kernel

/-- `AgentLast` rejects an empty option 82, and every `circuitIdOption` result is valid. -/
example : ¬ AgentLast (.ok [.tlv 53 [1], .tlv 82 [], .stop] true) (.tlv 82 []) ∧
    ∀ a, circuitIdOption (List.replicate 253 7) = some a → agentOk a = true :=
  ⟨fun h => absurd h.1 (by decide), fun _ h => circuitIdOption_agentOk h⟩

/-- PAD (RFC 2132 §3.1) is kept in a forwarded request's options, and the agent option goes before
END. -/
example : forwardOptions circuitIdItem [.pad, .tlv 53 [1], .pad, .stop] (.forward [10, 0, 0, 1] 1 true) =
    some [.pad, .tlv 53 [1], .pad, .tlv 82 [1, 1, 7], .stop] := by decide +kernel

/-- A BOOTREQUEST header with the given `op`, `hops`, `giaddr` and `flags`, for the Ethernet client
02:00:00:00:00:01. -/
def request (op hops : UInt8) (giaddr flags : Bytes) : Header :=
  ⟨op, 1, 6, hops, [0, 0, 0, 1], [0, 3], flags, zero4, zero4, zero4, giaddr,
    [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0, List.replicate 64 0, List.replicate 128 0⟩

/-- RFC 1542 §4.1.1: a relayed request keeps every BOOTP field except `giaddr` (filled with the relay
address) and `hops` (incremented), and its options octets get the agent option inserted before END,
every other octet kept (the fill after END too, so the message only grows). It is relayed only when
sent to BOOTPS (68 is discarded) with `op` BOOTREQUEST (RFC 1542 §2.1, §4.1), and an invalid agent
option to add stops it; a reforwarded request adds no option, so its options octets are relayed
unchanged. -/
example : relayRequest cfg cliSrc 67 false [53, 1, 1, 255, 0, 0] true circuitIdItem
      (request 1 0 zero4 [0, 0]) =
      some ({ request 1 0 zero4 [0, 0] with giaddr := [10, 0, 0, 1], hops := 1 },
        [53, 1, 1, 82, 3, 1, 1, 7, 255, 0, 0]) ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1] true circuitIdItem (request 1 0 zero4 [0, 0]) =
      some ({ request 1 0 zero4 [0, 0] with giaddr := [10, 0, 0, 1], hops := 1 },
        [53, 1, 1, 82, 3, 1, 1, 7]) ∧
    relayRequest cfg cliSrc 68 false [53, 1, 1, 255] true circuitIdItem (request 1 0 zero4 [0, 0]) =
      none ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 255] true circuitIdItem (request 2 0 zero4 [0, 0]) =
      none ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 255] true (.tlv 82 []) (request 1 0 zero4 [0, 0]) =
      none ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 255, 0, 0] true (.tlv 82 [])
      (request 1 2 [172, 16, 0, 1] [0, 0]) =
      some ({ request 1 2 [172, 16, 0, 1] [0, 0] with hops := 3 }, [53, 1, 1, 255, 0, 0]) := by
  decide +kernel

/-- The relay functions read the options octets themselves. An option 82 after END is not an option
(RFC 2132 §3.2: what follows END is not read), so on an untrusted circuit such a request is relayed
with the agent's option before END; a request whose options already carry option 82 is discarded on
that circuit; and an options field that does not walk (a length running past the end) is not
relayed. -/
example : relayRequest cfg cliSrc 67 false [53, 1, 1, 255, 82, 3, 1, 1, 9] true circuitIdItem
      (request 1 0 zero4 [0, 0]) =
      some ({ request 1 0 zero4 [0, 0] with giaddr := [10, 0, 0, 1], hops := 1 },
        [53, 1, 1, 82, 3, 1, 1, 7, 255, 82, 3, 1, 1, 9]) ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 82, 3, 1, 1, 9, 255] true circuitIdItem
      (request 1 0 zero4 [0, 0]) = none ∧
    relayRequest cfg cliSrc 67 false [53, 5, 1] true circuitIdItem (request 1 0 zero4 [0, 0]) = none := by
  decide +kernel

/-- A BOOTREPLY header whose `file` field holds octets that look like option 82. -/
def replyF : Header :=
  { reply [10, 0, 0, 1] [10, 0, 0, 7] [0x80, 0] with file := [82, 3, 1, 1, 7, 255] ++ List.replicate 122 0 }

/-- RFC 1542 §4.1.2: a relayed reply carries the received header unchanged, including a `file` field
holding option-82-like octets, which the agent neither parses nor removes (RFC 3046 §2.1). Option 82
is removed from the options octets by PAD of the same size; options without it are relayed
unchanged, fill after END included. It is relayed only when sent to BOOTPS, a reply whose `op` is
BOOTREQUEST is discarded, and an options field that does not walk is not relayed. -/
example : relayReply cfg bcastMac srv 67 false replyF [53, 1, 2, 82, 3, 1, 1, 7, 255] =
      some (⟨bcast4, bcastMac, 68, [10, 0, 0, 1]⟩, replyF, [53, 1, 2, 0, 0, 0, 0, 0, 255]) ∧
    relayReply cfg bcastMac srv 67 false replyF [53, 1, 2, 255, 0, 0] =
      some (⟨bcast4, bcastMac, 68, [10, 0, 0, 1]⟩, replyF, [53, 1, 2, 255, 0, 0]) ∧
    relayReply cfg bcastMac srv 68 false replyF [53, 1, 2, 255] = none ∧
    relayReply cfg bcastMac srv 67 false replyF [53, 9, 2] = none ∧
    replyVerdict cfg bcastMac srv false { replyF with op := 1 } srvOpts = .discard := by decide +kernel

/-- RFC 2131 Table 1: the relay functions accept only headers with the fixed field widths, which every
decoded header has. A request with a two-octet `xid`, and a reply with a one-octet `flags` and empty
`xid`, `secs`, `ciaddr`, `chaddr`, `sname` and `file`, are not relayed. -/
example : (decodeHeader (List.replicate 300 0)).map Header.wf = some true ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 255] true circuitIdItem
      { request 1 0 zero4 [0, 0] with xid := [0, 1] } = none ∧
    relayReply cfg bcastMac srv 67 false
      ⟨2, 1, 6, 0, [], [], [0x80], [], [10, 0, 0, 7], zero4, [10, 0, 0, 1], [], [], []⟩
      [53, 1, 2, 255] = none := by decide +kernel

/-- A request whose `file` field holds an option 82 and END, as an overloaded field would. -/
def requestF : Header :=
  { request 1 0 zero4 [0, 0] with file := [82, 3, 1, 1, 9, 255] ++ List.replicate 122 0 }

/-- RFC 2132 §9.3 and RFC 2131 §4.1: with Option Overload 1, the `file` field holds options, so an
option 82 there is present in the request (RFC 3046 §2.1): discarded on an untrusted circuit, and on
a trusted one relayed without a second option. With Option Overload 2 only `sname` holds options, so
the same `file` octets are not options and the agent option is added. An overload value of 4, an
overload option of two octets, and an overloaded field that does not walk are not relayed. -/
example : relayRequest cfg cliSrc 67 false [53, 1, 1, 52, 1, 1, 255] true circuitIdItem requestF =
      none ∧
    relayRequest { cfg with trusted := true } cliSrc 67 false [53, 1, 1, 52, 1, 1, 255] true
      circuitIdItem requestF =
      some ({ requestF with giaddr := [10, 0, 0, 1], hops := 1 }, [53, 1, 1, 52, 1, 1, 255]) ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 52, 1, 2, 255] true circuitIdItem requestF =
      some ({ requestF with giaddr := [10, 0, 0, 1], hops := 1 },
        [53, 1, 1, 52, 1, 2, 82, 3, 1, 1, 7, 255]) ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 52, 1, 4, 255] true circuitIdItem
      (request 1 0 zero4 [0, 0]) = none ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 52, 2, 1, 1, 255] true circuitIdItem
      (request 1 0 zero4 [0, 0]) = none ∧
    relayRequest cfg cliSrc 67 false [53, 1, 1, 52, 1, 1, 255] true circuitIdItem
      { request 1 0 zero4 [0, 0] with file := [12, 200] ++ List.replicate 126 0 } = none := by
  decide +kernel

/-- RFC 1542 §2.2 and RFC 2131 §2: the bits of `flags` after BROADCAST "MUST be set to zero by clients
and ignored by servers and relay agents": with them set, a reply is delivered exactly as with them
clear. -/
example : replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0x7f, 0xff]) srvOpts =
      replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0, 0]) srvOpts ∧
    replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0xff, 0xff]) srvOpts =
      replyVerdict cfg bcastMac srv false (reply [10, 0, 0, 1] [10, 0, 0, 7] [0x80, 0]) srvOpts := by
  decide +kernel

/-- The limit RFC 1812 §4.2.3.1 states ("the router obviously cannot recognize addresses of the form
{ <Network-prefix>, 0 } if the router has no interface to that network prefix"): with no known
prefix covering it, 172.16.0.0 cannot be told from a unicast address and passes. -/
example : validUnicast cfg [172, 16, 0, 0] = true ∧
    validUnicast { cfg with otherNets := [⟨[172, 16, 0, 0], 16⟩] } [172, 16, 0, 0] = false := by
  decide +kernel

end DhcpRelay.Examples.Dhcp
