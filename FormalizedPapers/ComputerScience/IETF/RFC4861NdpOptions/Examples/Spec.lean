/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4861NdpOptions.Spec

/-! RFC 4861 §4.6 examples and boundaries. -/

namespace NdpOptions.Examples

open NdpOptions NdpOptions.Spec

/-- A source link-layer address option for an Ethernet address (RFC 2464 §6). -/
example : walk [1, 1, 2, 0, 0, 0, 0, 0x10] = some [⟨1, 1, [2, 0, 0, 0, 0, 0x10]⟩] := by decide +kernel

/-- Length 0 invalidates the whole message (§4.6). -/
example : walk [1, 1, 2, 0, 0, 0, 0, 0x10, 14, 0] = none := by decide +kernel

/-- An option longer than the message. -/
example : walk [3, 4, 64, 0xc0] = none := by decide +kernel

/-- A dangling type octet. -/
example : walk [1] = none := by decide +kernel

/-- A prefix information option (§4.6.2, length 4) and an unknown type parse as options. -/
example : (walk ([3, 4] ++ List.replicate 30 0 ++ [14, 1, 0, 0, 0, 0, 0, 0])).map
    (·.map (fun o => (o.type, o.len))) = some [(3, 4), (14, 1)] := by decide +kernel

/-- Ethernet addresses of type-1 options; a length-2 option carries none. -/
example : lladdrs optSourceLla [⟨1, 1, [1, 2, 3, 4, 5, 6]⟩, ⟨1, 2, List.replicate 14 7⟩] =
    [[1, 2, 3, 4, 5, 6]] := by decide +kernel

/-- Address classes. -/
example : mcastScope allNodes = 2 := by decide +kernel
example : isMulticast allNodes = true := by decide +kernel
example : isSolicitedNode
    [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff, 0, 0, 1] = true := by decide +kernel
example : isUnspecified unspecified = true := by decide +kernel

/-- §7.1.1: the hop limit must be 255 and the message at least 24 octets. -/
example : nsValid ⟨254, 0, unspecified, allNodes, List.replicate 20 0⟩ = false := by decide +kernel
example : nsValid ⟨255, 0, [0xfe, 0x80] ++ List.replicate 14 1, allNodes,
    List.replicate 19 0⟩ = false := by decide +kernel

/-- §6.1.1: a solicitation from `::` is valid without a source link-layer address option and
invalid with one; from a link-local source the option is allowed. -/
example : rsValid 255 0 unspecified [0, 0, 0, 0] = true := by decide +kernel
example : rsValid 255 0 unspecified [0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0x10] = false := by
  decide +kernel
example : rsValid 255 0 ([0xfe, 0x80] ++ List.replicate 14 1)
    [0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0x10] = true := by decide +kernel

/-- IPv6 addresses are 16 octets: a solicitation or advertisement with a shorter source or
destination is invalid, and so is a router solicitation from a short source; a solicited
advertisement to a short source is not a permitted destination. -/
example : nsValid ⟨255, 0, [], [], List.replicate 20 0⟩ = false ∧
    nsValid ⟨255, 0, unspecified, [0xff, 0x02], List.replicate 20 0⟩ = false ∧
    naValid ⟨255, 0, [], allNodes, List.replicate 20 0⟩ = false ∧
    rsValid 255 0 [] [0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0x10] = false ∧
    raReplyOk [] [] = false ∧ raReplyOk unspecified allNodes = true := by decide +kernel

/-- §4.6.4: the MTU option (type 5, length 1, 16 reserved bits, 32-bit MTU). -/
example : Opt.mtu? ⟨5, 1, [0, 0, 0, 0, 0x05, 0xdc]⟩ = some 1500 ∧
    Opt.mtu? ⟨5, 2, List.replicate 14 0⟩ = none ∧
    Opt.mtu? ⟨1, 1, [0, 0, 0, 0, 0x05, 0xdc]⟩ = none := by decide +kernel
example : (walk [5, 1, 0, 0, 0, 0, 0x05, 0xdc]).map (·.map Opt.mtu?) = some [some 1500] := by
  decide +kernel

/- A 65,528-octet run of 8,191 one-unit options walks in one linear pass (evaluated, not
kernel-checked). -/
#guard (walk ((List.range 8191).flatMap fun _ => [14, 1, 0, 0, 0, 0, 0, 0])).map List.length =
  some 8191

/-- RFC 2464 §6: a length-one link-layer address option carries exactly six octets; a truncated
body is no Ethernet address. -/
example : Opt.ethAddr ⟨1, 1, []⟩ = none ∧ Opt.ethAddr ⟨1, 1, [1, 2, 3, 4, 5]⟩ = none ∧
    Opt.ethAddr ⟨1, 1, [1, 2, 3, 4, 5, 6]⟩ = some [1, 2, 3, 4, 5, 6] := by decide +kernel

/-- `isMulticast` classifies 16-octet addresses only: a short byte string starting with `0xff` is
not a multicast address. -/
example : isMulticast [0xff] = false ∧ isMulticast ([0xff, 0x02] ++ List.replicate 13 0) = false ∧
    isMulticast allNodes = true := by decide +kernel

/-- Only Source and Target Link-Layer Address options carry an Ethernet address: an MTU option
of the same length and body size is not one. -/
example : Opt.ethAddr ⟨optMtu, 1, [0, 0, 0, 0, 5, 220]⟩ = none ∧
    lladdrs optMtu [⟨optMtu, 1, [0, 0, 0, 0, 5, 220]⟩] = [] ∧
    Opt.ethAddr ⟨optTargetLla, 1, [1, 2, 3, 4, 5, 6]⟩ = some [1, 2, 3, 4, 5, 6] := by decide +kernel

end NdpOptions.Examples
