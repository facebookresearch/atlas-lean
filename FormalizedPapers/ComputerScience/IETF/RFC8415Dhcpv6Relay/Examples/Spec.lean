/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8415Dhcpv6Relay.Spec

/-!
# Spec examples: RFC 8415 relay messages and options

RFC examples, boundaries and conformance checks for `Spec`.
-/

namespace Dhcpv6Relay.Examples

open Dhcpv6Relay Spec

/-- `2001:db8:<b>::<c>` (RFC 3849 documentation prefix). -/
def addr (b c : UInt8) : Bytes := [0x20, 0x01, 0x0d, 0xb8, 0, b] ++ List.replicate 9 0 ++ [c]

/-- Relay A's address. -/
def relayA : Bytes := addr 0x0a 0x01
/-- Relay B's address. -/
def relayB : Bytes := addr 0x0b 0x01
/-- Client C's link-local address. -/
def clientC : Bytes := [0xfe, 0x80] ++ List.replicate 13 0 ++ [0x0c]
/-- An address on C's link. -/
def linkC : Bytes := addr 0x0c 0x00
/-- The server's response to C. -/
def response : Bytes := [7, 1, 2, 3]
/-- Relay A's link-local address on C's link. -/
def aLinkLocal : Bytes := [0xfe, 0x80] ++ List.replicate 13 0 ++ [0x0a]

/-- Relay A's view of the interface C's message arrived on: C's link is 2001:db8:c::/64,
A's link-local address there is `aLinkLocal`; `ids` says which link-addresses identify the
interface. -/
def ifcA (ids : Bytes → Bool) : Iface :=
  { onLink := fun a => decide (a.take 8 = linkC.take 8), onLinkAvailable := true,
    linkLocal := fun a => decide (a = aLinkLocal), global := fun a => decide (a.take 8 = linkC.take 8),
    identifies := ids }

/-- The same interface when the relay has no address from C's prefix. -/
def ifcAnoGua (ids : Bytes → Bool) : Iface :=
  { ifcA ids with onLink := fun _ => false, onLinkAvailable := false }

/-- Relay B's view of the interface A's Relay-forward arrived on. -/
def ifcB : Iface :=
  { onLink := fun _ => false, onLinkAvailable := false, linkLocal := fun _ => false,
    global := fun a => decide (a = relayB), identifies := fun _ => false }

/-! ## Options (§21.1) -/

example : encodeOpt ⟨optionRelayMsg, [7, 1, 2, 3]⟩ = [0, 9, 0, 4, 7, 1, 2, 3] := by decide
example : walk [0, 18, 0, 2, 0xaa, 0xbb, 0, 9, 0, 1, 7] =
    some [⟨18, [0xaa, 0xbb]⟩, ⟨9, [7]⟩] := by decide
example : walk [] = some [] := by decide
/-- A zero-length option is well formed. -/
example : walk [0, 9, 0, 0] = some [⟨9, []⟩] := by decide
/-- Boundaries: a short header (1 to 3 octets) or data running past the end is malformed. -/
example : walk [0] = none := by decide
example : walk [0, 9, 0] = none := by decide
example : walk [0, 9, 0, 2, 7] = none := by decide
example : walk [0, 9, 0, 1, 7, 0] = none := by decide
/-- Option length 65535 is read as 65535. -/
example : walk [0, 9, 0xff, 0xff] = none := by decide
/-- §16: unknown option codes are kept as options; nothing is discarded. -/
example : walk [0xff, 0xff, 0, 0] = some [⟨65535, []⟩] := by decide
/-- A long run: 1024 zero-length options (4096 octets), one walk step each. -/
example : walk (List.flatten (List.replicate 1024 [0, 9, 0, 0])) =
    some (List.replicate 1024 ⟨9, []⟩) := by decide +kernel
/-- The run ends in data running past the end: malformed, wherever it occurs. -/
example : walk (List.flatten (List.replicate 1024 [0, 9, 0, 0]) ++ [0, 9, 0, 1]) = none := by
  decide +kernel

/-! ## Relay header (§9) -/

example : decodeRelay (List.replicate 33 0) = none := by decide
example : (decodeRelay (encodeRelay ⟨relayForw, 3, relayA, clientC, [1, 2]⟩)) =
    some ⟨relayForw, 3, relayA, clientC, [1, 2]⟩ := by decide

/-! ## Addresses -/

example : isGlobalUnicast relayA = true := by decide
example : isGlobalUnicast zeroAddr = false := by decide
example : isGlobalUnicast clientC = false := by decide
example : isLinkLocal clientC = true := by decide
/-- RFC 4291 §2.5.6: fe80::1 and fe80::ffff:ffff:ffff:ffff are link-local. The 54 bits after the
ten-bit tag are zero, so fe80:1::1, fe80:0:0:1::1 (the last of the 54 bits set) and febf::1, all
three inside fe80::/10, are not, and neither is fec0::1, outside it. -/
example : isLinkLocal ([0xfe, 0x80] ++ List.replicate 13 0 ++ [1]) = true := by decide
example : isLinkLocal ([0xfe, 0x80] ++ List.replicate 6 0 ++ List.replicate 8 0xff) = true := by
  decide
example : isLinkLocal ([0xfe, 0x80, 0, 1] ++ List.replicate 11 0 ++ [1]) = false := by decide
example : isLinkLocal ([0xfe, 0x80] ++ List.replicate 5 0 ++ [1] ++ List.replicate 7 0 ++ [1]) =
    false := by decide
example : isLinkLocal ([0xfe, 0xbf] ++ List.replicate 13 0 ++ [1]) = false := by decide
example : isLinkLocal ([0xfe, 0xc0] ++ List.replicate 13 0 ++ [1]) = false := by decide
/-- An address is 16 octets. -/
example : isLinkLocal ([0xfe, 0x80] ++ List.replicate 14 0 ++ [1]) = false := by decide
example : isGlobalUnicast ([0xfd] ++ List.replicate 15 1) = true := by decide
example : isGlobalUnicast ([0xff, 0x05] ++ List.replicate 13 0 ++ [3]) = false := by decide
/-- Site-local (fec0::/10) and IPv4-mapped (::ffff:192.0.2.1) addresses are neither GUA nor ULA. -/
example : isGlobalUnicast ([0xfe, 0xc0] ++ List.replicate 14 0) = false := by decide
example : isGlobalUnicast (List.replicate 10 0 ++ [0xff, 0xff, 192, 0, 2, 1]) = false := by decide
example : isGlobalUnicast (List.replicate 15 0 ++ [1]) = false := by decide

/-! ## §19.2 and §19.3: RFC 8415 Figure 10

Client C's message was relayed by A, then by B. The server sends B the Relay-reply of
Figure 10. B relays the inner Relay-reply to A on port 547; A relays the response to C on
port 546. -/

/-- The Relay-reply B relays to A. -/
def innerReply : Bytes :=
  encodeRelay ⟨relayRepl, 0, linkC, clientC, encodeOpts [⟨optionRelayMsg, response⟩]⟩

/-- The server's Relay-reply to B (Figure 10). -/
def figure10 : Bytes :=
  encodeRelay ⟨relayRepl, 1, zeroAddr, relayA, encodeOpts [⟨optionRelayMsg, innerReply⟩]⟩

example : relayReply figure10 = some ⟨.unspecified, relayA, agentPort, innerReply⟩ := by decide
example : relayReply innerReply = some ⟨.linkAddr linkC, clientC, clientPort, response⟩ := by
  decide

/-- With an Interface-Id option, the Interface-Id names the link. -/
example : relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, clientC,
    encodeOpts [⟨optionInterfaceId, [1, 2]⟩, ⟨optionRelayMsg, response⟩]⟩) =
    some ⟨.interfaceId [1, 2], clientC, clientPort, response⟩ := by decide

/-- An encapsulated Relay-forward also goes to port 547 (RFC 9915 §7.2). -/
example : (relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, relayA,
    encodeOpts [⟨optionRelayMsg, [12, 0]⟩]⟩)).map (·.dstPort) = some agentPort := by decide
/-- An empty Relay Message carries no DHCP message: not relayed. -/
example : relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, clientC,
    encodeOpts [⟨optionRelayMsg, []⟩]⟩) = none := by decide
/-- No Relay Message option, or two: not relayed. -/
example : relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, clientC, []⟩) = none := by decide
example : relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, clientC,
    encodeOpts [⟨optionRelayMsg, response⟩, ⟨optionRelayMsg, response⟩]⟩) = none := by decide

/-- A Relay-forward is not a Relay-reply. -/
example : relayReply (encodeRelay ⟨relayForw, 0, zeroAddr, clientC,
    encodeOpts [⟨optionRelayMsg, response⟩]⟩) = none := by decide

/-- §19.3: the server's Relay-reply to A's Relay-forward copies the header and Interface-Id. -/
def aForwardIid : Bytes :=
  encodeRelay ⟨relayForw, 0, linkC, clientC,
    encodeOpts [⟨optionInterfaceId, [5]⟩, ⟨optionRelayMsg, [3, 0, 0, 1]⟩]⟩
example : (serverReplyFor aForwardIid response).bind relayReply =
    some ⟨.interfaceId [5], clientC, clientPort, response⟩ := by decide
/-- No §19.3 reply to a non-Relay-forward or with an empty response. -/
example : serverReplyFor figure10 response = none := by decide
example : serverReplyFor aForwardIid [] = none := by decide
/-- §9.1, §21.10: a Relay-forward without a Relay Message option, with two, or with an empty
one, gets no reply. -/
example : serverReplyFor (encodeRelay ⟨relayForw, 0, linkC, clientC,
    encodeOpts [⟨optionRelayMsg, []⟩]⟩) response = none := by decide
example : serverReplyFor (encodeRelay ⟨relayForw, 0, linkC, clientC, []⟩) response = none := by
  decide
example : serverReplyFor (encodeRelay ⟨relayForw, 0, linkC, clientC,
    encodeOpts [⟨optionRelayMsg, [3, 0, 0, 1]⟩, ⟨optionRelayMsg, [3, 0, 0, 1]⟩]⟩) response =
    none := by
  decide
/-- §16: unknown options in a Relay-reply are ignored; the delivery is the same. -/
example : relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, clientC,
    encodeOpts [⟨77, [1]⟩, ⟨optionInterfaceId, [5]⟩, ⟨65535, []⟩, ⟨optionRelayMsg, response⟩]⟩) =
    relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, clientC,
      encodeOpts [⟨optionInterfaceId, [5]⟩, ⟨optionRelayMsg, response⟩]⟩) := by decide
/-- The same with a long run: 1024 zero-length unknown options before the Relay Message option. -/
example : relayReply (encodeRelay ⟨relayRepl, 0, zeroAddr, clientC,
    List.flatten (List.replicate 1024 [0, 77, 0, 0]) ++ encodeOpts [⟨optionRelayMsg, response⟩]⟩) =
    some ⟨.unspecified, clientC, clientPort, response⟩ := by decide +kernel

/-! ## §19.1: relaying toward the server -/

/-- A client request. -/
def request : Bytes := [3, 1, 2, 3]

/-- §19.1.1: A relays C's request with link-address `linkC`. -/
def aForward : Bytes :=
  encodeRelay ⟨relayForw, 0, linkC, clientC, encodeOpts [⟨optionRelayMsg, request⟩]⟩

example : role request = .fromClient := by decide
example : forwardOk (ifcA fun a => decide (a = linkC)) clientC request aForward = true := by
  decide
/-- A link-local link-address of the receiving interface is allowed (not recommended) only when
no address from C's prefix is available. -/
example : forwardOk (ifcAnoGua fun _ => false) clientC request
    (encodeRelay ⟨relayForw, 0, aLinkLocal, clientC, encodeOpts
      [⟨optionInterfaceId, [1]⟩, ⟨optionRelayMsg, request⟩]⟩) = true := by decide
example : forwardOk (ifcA fun _ => false) clientC request
    (encodeRelay ⟨relayForw, 0, aLinkLocal, clientC, encodeOpts
      [⟨optionInterfaceId, [1]⟩, ⟨optionRelayMsg, request⟩]⟩) = false := by decide
/-- `ifcAnoGua` with a configuration that lists every address as a link-local address of the
receiving interface. -/
def ifcAnyLinkLocal : Iface := { ifcAnoGua fun _ => false with linkLocal := fun _ => true }
/-- fe80:1::a is outside fe80::/64, so it is not a link-local link-address (RFC 4291 §2.5.6)
even when the configuration lists it; fe80::a is. -/
example : forwardOk ifcAnyLinkLocal clientC request
    (encodeRelay ⟨relayForw, 0, [0xfe, 0x80, 0, 1] ++ List.replicate 11 0 ++ [0x0a], clientC,
      encodeOpts [⟨optionInterfaceId, [1]⟩, ⟨optionRelayMsg, request⟩]⟩) = false := by decide
example : forwardOk ifcAnyLinkLocal clientC request
    (encodeRelay ⟨relayForw, 0, aLinkLocal, clientC, encodeOpts
      [⟨optionInterfaceId, [1]⟩, ⟨optionRelayMsg, request⟩]⟩) = true := by decide
/-- Link-address 0 is not a value §19.1.1 describes, with or without an address from C's
prefix. -/
example : forwardOk (ifcAnoGua fun _ => false) clientC request
    (encodeRelay ⟨relayForw, 0, zeroAddr, clientC, encodeOpts
      [⟨optionInterfaceId, [1]⟩, ⟨optionRelayMsg, request⟩]⟩) = false := by decide
example : forwardOk (ifcA fun _ => false) clientC request
    (encodeRelay ⟨relayForw, 0, zeroAddr, clientC, encodeOpts
      [⟨optionInterfaceId, [1]⟩, ⟨optionRelayMsg, request⟩]⟩) = false := by decide
/-- Someone else's link-local address, or a GUA from another link, is not. -/
example : forwardOk (ifcA fun _ => true) clientC request
    (encodeRelay ⟨relayForw, 0, clientC, clientC, encodeOpts [⟨optionRelayMsg, request⟩]⟩) =
    false := by decide
example : forwardOk (ifcA fun _ => true) clientC request
    (encodeRelay ⟨relayForw, 0, relayB, clientC, encodeOpts [⟨optionRelayMsg, request⟩]⟩) =
    false := by decide
/-- If link-address does not identify the interface, an Interface-Id option is required. -/
example : forwardOk (ifcA fun _ => false) clientC request aForward = false := by decide
/-- A nonzero hop count for a client message does not conform. -/
example : forwardOk (ifcA fun _ => true) clientC request
    (encodeRelay ⟨relayForw, 1, linkC, clientC, encodeOpts [⟨optionRelayMsg, request⟩]⟩) =
    false := by decide
/-- The relayed message must be verbatim. -/
example : forwardOk (ifcA fun _ => true) clientC request
    (encodeRelay ⟨relayForw, 0, linkC, clientC, encodeOpts [⟨optionRelayMsg, [3, 1, 2, 4]⟩]⟩) =
    false := by decide
/-- An empty message has no type octet and is not relayed. -/
example : forwardOk (ifcA fun _ => true) clientC []
    (encodeRelay ⟨relayForw, 0, linkC, clientC, encodeOpts [⟨optionRelayMsg, []⟩]⟩) =
    false := by decide
/-- An unrecognized message type is relayed as a client message (§19). -/
example : role [200, 0, 0, 0] = .fromClient := by decide

/-- §19.1.2: B relays A's Relay-forward. A's address is a GUA, so link-address is 0 and the
hop count goes from 0 to 1. -/
def bForward : Bytes :=
  encodeRelay ⟨relayForw, 1, zeroAddr, relayA, encodeOpts [⟨optionRelayMsg, aForward⟩]⟩

example : forwardOk ifcB relayA aForward bForward = true := by decide
/-- Keeping A's link-address instead of 0 does not conform. -/
example : forwardOk ifcB relayA aForward
    (encodeRelay ⟨relayForw, 1, linkC, relayA, encodeOpts [⟨optionRelayMsg, aForward⟩]⟩) =
    false := by decide
/-- A Relay-forward shorter than its header is not relayed as one. -/
example : forwardOk ifcB relayA [12, 0]
    (encodeRelay ⟨relayForw, 1, zeroAddr, relayA, encodeOpts [⟨optionRelayMsg, [12, 0]⟩]⟩) =
    false := by decide
/-- From a link-local source, B uses its own GUA as link-address (or an Interface-Id). -/
example : forwardOk ifcB aLinkLocal aForward
    (encodeRelay ⟨relayForw, 1, relayB, aLinkLocal, encodeOpts [⟨optionRelayMsg, aForward⟩]⟩) =
    true := by decide
example : forwardOk ifcB aLinkLocal aForward
    (encodeRelay ⟨relayForw, 1, zeroAddr, aLinkLocal, encodeOpts [⟨optionRelayMsg, aForward⟩]⟩) =
    false := by decide
/-- Hop count boundary (§7.6): 7 is relayed, 8 is discarded. -/
def fwdHop (h : UInt8) : Bytes :=
  encodeRelay ⟨relayForw, h, linkC, clientC, encodeOpts [⟨optionRelayMsg, request⟩]⟩
example : mustDiscard (fwdHop 7) = false := by decide
example : mustDiscard (fwdHop 8) = true := by decide
/-- Too short to carry a hop-count field: not a Relay-forward to discard (nor to relay). -/
example : mustDiscard [12, 8] = false := by decide
example : forwardOk ifcB relayA (fwdHop 7)
    (encodeRelay ⟨relayForw, 8, zeroAddr, relayA, encodeOpts [⟨optionRelayMsg, fwdHop 7⟩]⟩) =
    true := by decide
example : forwardOk ifcB relayA (fwdHop 8)
    (encodeRelay ⟨relayForw, 9, zeroAddr, relayA, encodeOpts [⟨optionRelayMsg, fwdHop 8⟩]⟩) =
    false := by decide
/-- A Relay-reply is never relayed toward the server. -/
example : forwardOk ifcB relayA innerReply
    (encodeRelay ⟨relayForw, 0, linkC, relayA, encodeOpts [⟨optionRelayMsg, innerReply⟩]⟩) =
    false := by decide

end Dhcpv6Relay.Examples
