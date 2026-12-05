/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Spec.Message

/-!
# RFC 8489 §14.1-14.2 (XOR-)MAPPED-ADDRESS

XOR-RELAYED-ADDRESS (RFC 8656 §18.5) has the same encoding as XOR-MAPPED-ADDRESS, so these
definitions apply to it as well.
-/

namespace Stun

/-- Family code, port and address octets of a (XOR-)MAPPED-ADDRESS value. -/
structure TransportAddress where
  /-- The address family: 0x01 for IPv4, 0x02 for IPv6. -/
  family : Nat
  /-- The port. -/
  port : Nat
  /-- The address octets, 4 or 16. -/
  addr : Bytes
deriving DecidableEq, Repr

/-- §14.2: X-Address is the address XOR the magic cookie (IPv4) or XOR the cookie
followed by the 96-bit transaction ID (IPv6), in network byte order. -/
def xorMask (tid : Bytes) (family : Nat) : Bytes :=
  if family = 1 then cookieBytes else cookieBytes ++ tid

/-- §14.1/§14.2 on receive: the first octet is ignored; family 0x01 carries 4 address
octets and 0x02 carries 16. Anything else is unsupported (`none`; §6.3.3 says such an
attribute SHOULD be ignored). X-Port is XORed with the top 16 bits of the cookie. -/
def decodeXorAddress (tid : Bytes) : Bytes → Option TransportAddress
  | _ :: f :: p0 :: p1 :: x =>
    if (f = 1 ∧ x.length = 4) ∨ (f = 2 ∧ x.length = 16) then
      some ⟨f.toNat, be [p0, p1] ^^^ 0x2112, xorBytes x (xorMask tid f.toNat)⟩
    else none
  | _ => none

/-- §14.1 MAPPED-ADDRESS on receive (no XOR). -/
def decodeMappedAddress : Bytes → Option TransportAddress
  | _ :: f :: p0 :: p1 :: x =>
    if (f = 1 ∧ x.length = 4) ∨ (f = 2 ∧ x.length = 16) then
      some ⟨f.toNat, be [p0, p1], x⟩
    else none
  | _ => none

/-- §14.2 on send; the first octet is zero. -/
def encodeXorAddress (tid : Bytes) (a : TransportAddress) : Bytes :=
  [0, UInt8.ofNat a.family] ++ enc16 (a.port ^^^ 0x2112) ++
    xorBytes a.addr (xorMask tid a.family)

/-- A port and an IPv4 or IPv6 address. -/
def TransportAddress.Valid (a : TransportAddress) : Prop :=
  a.port < 65536 ∧ ((a.family = 1 ∧ a.addr.length = 4) ∨ (a.family = 2 ∧ a.addr.length = 16))

theorem xor_xor_cancel (p m : Nat) : p ^^^ m ^^^ m = p := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem port_roundtrip (p : Nat) (hp : p < 65536) :
    be (enc16 (p ^^^ 0x2112)) ^^^ 0x2112 = p := by
  have : p ^^^ 0x2112 < 2 ^ 16 := Nat.xor_lt_two_pow (by omega) (by decide)
  rw [be_enc16, Nat.mod_eq_of_lt (by omega), xor_xor_cancel]

/-- Decoding inverts encoding for every valid address and 96-bit transaction ID. -/
theorem decode_encodeXorAddress (tid : Bytes) (htid : tid.length = 12)
    (a : TransportAddress) (ha : a.Valid) :
    decodeXorAddress tid (encodeXorAddress tid a) = some a := by
  obtain ⟨family, port, addr⟩ := a
  obtain ⟨hp, ⟨hf, hl⟩ | ⟨hf, hl⟩⟩ := ha <;> simp only at hp hf hl <;> subst hf
  · have hm : addr.length = (xorMask tid 1).length := by simp [xorMask, cookieBytes, hl]
    have hx : (xorBytes addr (xorMask tid 1)).length = 4 := by
      simp [length_xorBytes, hl, xorMask, cookieBytes]
    simp only [encodeXorAddress, enc16, List.cons_append, List.nil_append, decodeXorAddress]
    rw [ite_eq_left (Or.inl ⟨by decide, hx⟩)]
    simp only [show (UInt8.ofNat 1).toNat = 1 from rfl, Option.some.injEq,
      TransportAddress.mk.injEq, true_and]
    rw [← enc16, port_roundtrip _ hp]
    exact ⟨rfl, xorBytes_xorBytes _ _ hm⟩
  · have hm : addr.length = (xorMask tid 2).length := by
      simp [xorMask, cookieBytes, hl, htid]
    have hx : (xorBytes addr (xorMask tid 2)).length = 16 := by
      simp [length_xorBytes, hl, xorMask, cookieBytes, htid]
    simp only [encodeXorAddress, enc16, List.cons_append, List.nil_append, decodeXorAddress]
    rw [ite_eq_left (Or.inr ⟨by decide, hx⟩)]
    simp only [show (UInt8.ofNat 2).toNat = 2 from rfl, Option.some.injEq,
      TransportAddress.mk.injEq, true_and]
    rw [← enc16, port_roundtrip _ hp]
    exact ⟨rfl, xorBytes_xorBytes _ _ hm⟩

end Stun
