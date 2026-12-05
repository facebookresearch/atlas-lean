/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Spec.Ipv6
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Model.IPAddressV6

/-!
# folly `IPAddressV6` against RFC 4291 and RFC 3596

* `linkLocal_eq`, `mac_roundtrip`, `macFromEui64_sound`: the link-local constructor is RFC 4291
  Appendix A and §2.5.6, and `getMacAddressFromLinkLocal` inverts it.
* `toInverseArpaName_eq`: `toInverseArpaName` is the RFC 3596 §2.5 name of a 16-octet address.
* DA1, DA2, DE1: kernel-checked divergences of `fromInverseArpaName` and
  `getMacAddressFromLinkLocal`.
-/

namespace FollyCodec.Relation.Ipv6

open Spec.Ipv6 Model.IPAddressV6

theorem linkLocal_eq (mac : List UInt8) : linkLocalOfMac mac = Spec.Ipv6.linkLocal mac := by
  match mac with
  | [_, _, _, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem xor2_xor2 (m : UInt8) : m ^^^ 0x02 ^^^ 0x02 = m := by
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- `getMacAddressFromLinkLocal` recovers the MAC address of every address the link-local
constructor builds. -/
theorem mac_roundtrip (m0 m1 m2 m3 m4 m5 : UInt8) :
    macFromLinkLocal (linkLocalOfMac [m0, m1, m2, m3, m4, m5]) = some [m0, m1, m2, m3, m4, m5] := by
  simp [macFromLinkLocal, isLinkLocal, macFromEui64, linkLocalOfMac, xor2_xor2,
    show ((128 : UInt8) &&& 192) = 128 by decide]

/-- A MAC address returned by `getMacAddressFromEUI64` is the one whose modified EUI-64
identifier is the low 64 bits of the address. -/
theorem macFromEui64_sound (a mac : List UInt8) (hl : a.length = 16)
    (h : macFromEui64 a = some mac) :
    ∃ m0 m1 m2 m3 m4 m5, mac = [m0, m1, m2, m3, m4, m5] ∧
      a.drop 8 = modifiedEui64 m0 m1 m2 m3 m4 m5 := by
  match a, hl with
  | [_, _, _, _, _, _, _, _, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    simp only [macFromEui64, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, _, _, _, _, _, rfl, by simp [modifiedEui64, xor2_xor2]⟩
    · cases h

theorem forall_uint8 {P : UInt8 → Prop} (h : ∀ n, n < 256 → P (UInt8.ofNat n)) : ∀ c, P c := by
  intro c
  have := h c.toNat c.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem lut_lo : ∀ b : UInt8, lut.getD (b.toNat &&& 0xf) 0 = hexDigit (b.toNat % 16) :=
  forall_uint8 (by decide +kernel)

theorem lut_hi : ∀ b : UInt8, lut.getD (b.toNat >>> 4) 0 = hexDigit (b.toNat / 16) :=
  forall_uint8 (by decide +kernel)

theorem joinDots_append (rest : List UInt8) :
    ∀ l : List UInt8, l ≠ [] → joinDots l ++ 46 :: rest = l.flatMap (fun c => [c, 46]) ++ rest
  | [c], _ => rfl
  | c :: d :: l, _ => by
    simp only [joinDots, List.cons_append, List.flatMap_cons, List.cons.injEq, true_and]
    rw [joinDots_append rest (d :: l) (List.cons_ne_nil _ _)]
    simp

/-- `toInverseArpaName` is the RFC 3596 §2.5 name of every IPv6 address (16 octets). -/
theorem toInverseArpaName_eq (a : List UInt8) (h16 : a.length = 16) :
    toInverseArpaName a = reverseName a := by
  have h : a ≠ [] := by
    intro e
    simp [e] at h16
  unfold toInverseArpaName reverseName
  rw [show arpaSuffix = 46 :: ip6arpa from rfl, joinDots_append]
  · simp only [lut_lo, lut_hi, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append]
  · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil a h
    intro he
    rw [List.flatMap_eq_nil_iff] at he
    exact absurd (he b (List.mem_reverse.mpr hb)) (List.cons_ne_nil _ _)

/-- The RFC 3596 §2.5 example: `4321:0:1:2:3:4:567:89ab`. -/
def example6 : List UInt8 :=
  [0x43, 0x21, 0x00, 0x00, 0x00, 0x01, 0x00, 0x02, 0x00, 0x03, 0x00, 0x04, 0x05, 0x67, 0x89, 0xab]

/-- `fromInverseArpaName` reads back the name `toInverseArpaName` writes for the example. -/
theorem arpa_example :
    fromInverseArpaName (toInverseArpaName example6) = some example6 ∧
      parseReverseName (reverseName example6) = some example6 := by
  decide +kernel

/-- DA1: a label longer than one digit is accepted and only its first character read; RFC 3596
§2.5 names have one-digit labels. Here the first label is `bz`. -/
theorem da1_long_label :
    fromInverseArpaName ([98, 122] ++ (toInverseArpaName example6).drop 1) = some example6 ∧
      parseReverseName ([98, 122] ++ (reverseName example6).drop 1) = none := by
  decide +kernel

/-- DA2: the suffix must be `.ip6.arpa` in lower case; the RFC's own example is written
`IP6.ARPA`, and DNS names compare case-insensitively. -/
theorem da2_upper_suffix :
    fromInverseArpaName ((reverseName example6).take 64 ++ [73, 80, 54, 46, 65, 82, 80, 65]) =
        none ∧
      parseReverseName ((reverseName example6).take 64 ++ [73, 80, 54, 46, 65, 82, 80, 65]) =
        some example6 := by
  decide +kernel

/-- DE1: `getMacAddressFromLinkLocal` accepts any address in `fe80::/10`, such as
`fe80:1::211:22ff:fe33:4455`, outside the `fe80::/64` format of RFC 4291 §2.5.6. -/
theorem de1_link_local_prefix :
    macFromLinkLocal [0xfe, 0x80, 0x00, 0x01, 0, 0, 0, 0, 0x02, 0x11, 0x22, 0xff, 0xfe, 0x33,
      0x44, 0x55] = some [0x00, 0x11, 0x22, 0x33, 0x44, 0x55] := by
  decide

end FollyCodec.Relation.Ipv6
