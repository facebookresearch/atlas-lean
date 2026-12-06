/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7911BgpAddPath.Spec.Nlri
import FormalizedPapers.ComputerScience.IETF.RFC7911BgpAddPath.Spec.Session
import FormalizedPapers.ComputerScience.IETF.RFC7911BgpAddPath.Spec.Fsm

/-!
# Specification examples: NLRI encodings, AS4_PATH reconstruction, message limits, FSM rows

The decoding cases are closed by `decide +kernel` or `decide`; the `luMax` cases also apply the
round-trip theorem `Spec.labeledNlri_flatMap_encLabeled` and unfold `Spec.LabeledEncodable`.
-/

namespace Bgp2Test

open Bgp2

/-- RFC 7911 §3: Path Identifier 7, then `<8, 10>`. -/
def addPathV4 : Bytes := [0, 0, 0, 7, 8, 10]

example : Spec.nlri 4 true 7 addPathV4 = some [⟨some 7, [], ⟨8, [10, 0, 0, 0]⟩⟩] := by
  decide +kernel

/-- Without ADD-PATH the same octets are three zero-length prefixes, a /7 prefix carried by
`8`, and a truncated /10 prefix. -/
example : Spec.nlri 4 false 7 addPathV4 = none := by decide +kernel

/-- A Path Identifier cut short, and one with no Length after it. -/
example : Spec.nlri 4 true 4 [0, 0, 7] = none := by decide +kernel
example : Spec.nlri 4 true 5 [0, 0, 0, 7] = none := by decide +kernel

/-- RFC 7606 §5.3: an IPv4 prefix longer than 32 bits. -/
example : Spec.nlri 4 false 7 [33, 10, 0, 0, 0, 0] = none := by decide +kernel

/-- An IPv6 /64 with Path Identifier 2^32 - 1. -/
def v6 : Bytes := [255, 255, 255, 255, 64, 0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0xff]

example : (Spec.nlri 16 true 14 v6).isSome = true := by decide +kernel

/-- RFC 8277 §2.2: 10.1.0.0/16 bound to label 1000 (field 0x003E81, S set). -/
def lu : Bytes := [40, 0x00, 0x3e, 0x81, 10, 1]

example : Spec.labeledNlri 4 false false 7 lu = some [⟨none, [1000], ⟨16, [10, 1, 0, 0]⟩⟩] := by
  decide +kernel

/-- RFC 8277 §2.2: Rsrv bits are ignored on reception. -/
example : Spec.labeledNlri 4 false false 7 [40, 0x00, 0x3e, 0x8f, 10, 1] =
    some [⟨none, [1000], ⟨16, [10, 1, 0, 0]⟩⟩] := by decide +kernel

/-- RFC 8277 §2.4: withdrawing 10.1.0.0/16 with Compatibility 0x800000. -/
def luWithdraw : Bytes := [40, 0x80, 0, 0, 10, 1]

example : Spec.labeledNlri 4 false true 7 luWithdraw = some [⟨none, [], ⟨16, [10, 1, 0, 0]⟩⟩] := by
  decide +kernel

/-- RFC 8277 §2.2: a Length below 24 cannot hold the label field, even with the three label
octets present. -/
example : Spec.labeledNlri 4 false false 3 [8, 0, 0, 0] = none := by decide +kernel

/-- RFC 8277 §2.2: 10.1.0.0/16 bound to the largest 20-bit label, `2 ^ 20 - 1`. -/
def luMax : Route := ⟨none, [2 ^ 20 - 1], ⟨16, [10, 1, 0, 0]⟩⟩

/-- `luMax` has one label below 2^20, so the round-trip theorem covers it. -/
theorem luMax_encodable : Spec.LabeledEncodable 4 false luMax :=
  ⟨⟨by decide, rfl, by decide, by decide⟩, by decide, rfl, by simp [luMax], _, rfl, by decide⟩

/-- `encLabeled` writes the route's own label, and `labeledNlri` reads the route back. -/
example : Spec.labeledNlri 4 false false 1 ([luMax].flatMap Spec.encLabeled) = some [luMax] :=
  Spec.labeledNlri_flatMap_encLabeled (by simp [luMax_encodable]) (by decide)

example : Spec.labeledNlri 4 false false 7 (Spec.encLabeled luMax) = some [luMax] := by
  decide +kernel

/-- Label `2 ^ 20` does not fit the 20-bit Label field: the route is not `LabeledEncodable`, and its
encoding comes back with label 0. -/
example : ¬ Spec.LabeledEncodable 4 false { luMax with labels := [2 ^ 20] } ∧
    Spec.labeledNlri 4 false false 7 (Spec.encLabeled { luMax with labels := [2 ^ 20] }) =
      some [{ luMax with labels := [0] }] := by
  refine ⟨fun ⟨_, _, _, _, l, hl, hlt⟩ => ?_, by decide +kernel⟩
  simp at hl
  omega

/-- RFC 8277 §2: without the Multiple Labels Capability an NLRI binds exactly one label. A route
with no label, or with two, is not `LabeledEncodable`; its labeled encoding comes back with one
label, 0 or the first. -/
example : ¬ Spec.LabeledEncodable 4 false { luMax with labels := [] } ∧
    ¬ Spec.LabeledEncodable 4 false { luMax with labels := [1, 2] } ∧
    Spec.labeledNlri 4 false false 7 (Spec.encLabeled { luMax with labels := [] }) =
      some [{ luMax with labels := [0] }] ∧
    Spec.labeledNlri 4 false false 7 (Spec.encLabeled { luMax with labels := [1, 2] }) =
      some [{ luMax with labels := [1] }] := by
  refine ⟨fun ⟨_, _, _, _, l, hl, _⟩ => ?_, fun ⟨_, _, _, _, l, hl, _⟩ => ?_, by decide +kernel,
    by decide +kernel⟩ <;> simp at hl

/-- RFC 6793 §4.2.3 when AS4_PATH is longer than AS_PATH: AS4_PATH is ignored. -/
example : Spec.reconstruct [100] [4200000000, 300] = [100] := by decide

/-- RFC 6793 §4.2.3 when AS_PATH is at least as long: its leading AS numbers are prepended to
AS4_PATH, so the path keeps AS_PATH's length. In AS_PATH, AS_TRANS (23456) stands for the
non-mappable 4200000000, while the mappable 300 appears as itself (§4.2.2). -/
example : Spec.reconstruct [100, 200, 23456, 300] [4200000000, 300] = [100, 200, 4200000000, 300] := by
  decide

/-- RFC 8654: OPEN stays at 4096 even after advertising the capability, and a KEEPALIVE is always
the 19-octet header (RFC 4271 §4.4). -/
example : Spec.maxMessageLength 1 true = 4096 ∧ Spec.maxMessageLength 4 true = 19 ∧
    Spec.maxMessageLength 4 false = 19 ∧ Spec.maxMessageLength 2 true = 65535 ∧
    Spec.maxMessageLength 2 false = 4096 := by decide

/-- RFC 4271 §8.2.2 rows. -/
example : Spec.step .openSent .openOk = some ⟨.openConfirm, none, false⟩ := by decide
example : Spec.step .openConfirm .keepalive = some ⟨.established, none, false⟩ := by decide
example : Spec.step .established .update = some ⟨.established, none, true⟩ := by decide
example : Spec.step .established .holdExpires = some ⟨.idle, some 4, false⟩ := by decide
example : Spec.step .openSent .keepalive = some ⟨.idle, some 5, false⟩ := by decide

/-- Fuel that runs out before the field ends gives `none`, as does a trailing 33-bit IPv4 prefix. -/
example : Spec.nlri 4 false 0 [24, 192, 0, 2] = none ∧ Spec.nlri 4 false 2 [24, 192, 0, 2, 33] = none ∧
    Spec.labeledNlri 4 false false 0 [48, 0, 0, 0x11, 192, 0, 2] = none := by decide

/-- The Hold Timer restarts on KeepAlive and Update only when the negotiated Hold Time is
nonzero: zero starts no timers, and a nonzero Hold Time restarts on both events. -/
example : Spec.restartsHold 0 .openConfirm .keepalive = false ∧
    Spec.restartsHold 0 .established .update = false ∧
    Spec.restartsHold 90 .openConfirm .keepalive = true ∧
    Spec.restartsHold 90 .established .update = true ∧
    Spec.restartsHold 90 .established .keepalive = true ∧
    Spec.restartsHold 90 .openSent .keepalive = false := by decide

end Bgp2Test
