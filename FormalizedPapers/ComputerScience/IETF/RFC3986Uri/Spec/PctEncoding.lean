/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Bytes
import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Octets

/-!
# Percent-encoding (RFC 3986 §2.1, §2.4, §6.2.2.1, §6.2.2.2)

`pct-encoded = "%" HEXDIG HEXDIG`. §2.1: producers and normalizers SHOULD use
uppercase hex digits. §2.4: the `%` octet itself must be encoded to be used as
data. §6.2.2.1: the hex digits of a triplet are case-insensitive and normalize
to uppercase. §6.2.2.2: triplets of unreserved octets normalize to the octet.
-/

namespace Rfc3986Uri.Pct

/-- Value of a `HEXDIG` octet: the RFC 9309 development's `Robots.hexValue` as an octet
(`hexVal_map_toNat`). -/
def hexVal (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 65 ≤ c && c ≤ 70 then some (c - 55)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else none

/-- Uppercase hex digit of a nibble (§2.1 SHOULD). -/
def hexUpper (n : UInt8) : UInt8 := if n < 10 then n + 48 else n + 55

/-- The `pct-encoded` triplet of an octet, uppercase: the RFC 9309 development's
`Robots.percentEncode` (`triplet_eq_percentEncode`), written with the nibbles the decoding
proofs use. -/
def triplet (b : UInt8) : Bytes := [37, hexUpper (b >>> 4), hexUpper (b &&& 15)]

/-- Percent-encode every octet for which `keep` is false. -/
def encode (keep : UInt8 → Bool) : Bytes → Bytes
  | [] => []
  | b :: rest => if keep b then b :: encode keep rest else triplet b ++ encode keep rest

/-- Strict decoding: every `%` must begin a `pct-encoded` triplet. -/
def decode : Bytes → Option Bytes
  | [] => some []
  | 37 :: h :: l :: rest =>
    match hexVal h, hexVal l with
    | some x, some y => (fun r => (x * 16 + y) :: r) <$> decode rest
    | _, _ => none
  | 37 :: _ => none
  | b :: rest => (b :: ·) <$> decode rest

/-- Well-formed percent-encoding: every `%` begins a triplet. -/
def WellFormed (s : Bytes) : Prop := (decode s).isSome = true

/-- §6.2.2.1 + §6.2.2.2 normalization: decode triplets of unreserved octets,
uppercase every other triplet, leave all other octets unchanged. -/
def normalize : Bytes → Bytes
  | [] => []
  | 37 :: h :: l :: rest =>
    match hexVal h, hexVal l with
    | some x, some y =>
      let v := x * 16 + y
      (if isUnreserved v then [v] else triplet v) ++ normalize rest
    | _, _ => 37 :: normalize (h :: l :: rest)
  | b :: rest => b :: normalize rest

/-! ## Facts about nibbles, proved over all 256 octets -/

theorem hexVal_hexUpper_hi (b : UInt8) : hexVal (hexUpper (b >>> 4)) = some (b >>> 4) := by
  revert b; apply forall_uint8; decide +kernel

theorem hexVal_hexUpper_lo (b : UInt8) : hexVal (hexUpper (b &&& 15)) = some (b &&& 15) := by
  revert b; apply forall_uint8; decide +kernel

/-- `hexVal` agrees with the RFC 9309 development's `Robots.hexValue`. -/
theorem hexVal_map_toNat (c : UInt8) : (hexVal c).map UInt8.toNat = Robots.hexValue c := by
  revert c; apply forall_uint8; decide +kernel

/-- `triplet` is the RFC 9309 development's `Robots.percentEncode`. -/
theorem triplet_eq_percentEncode (b : UInt8) : triplet b = Robots.percentEncode b := by
  revert b; apply forall_uint8; decide +kernel

/-- `isUnreserved` is the RFC 9309 development's `Robots.isUnreserved`. -/
theorem isUnreserved_eq_robots (c : UInt8) : isUnreserved c = Robots.isUnreserved c := by
  revert c; apply forall_uint8; decide +kernel

theorem nibbles_recombine (b : UInt8) : (b >>> 4) * 16 + (b &&& 15) = b := by
  revert b; apply forall_uint8; decide +kernel

theorem hexUpper_hi_ne_pct (b : UInt8) : hexUpper (b >>> 4) ≠ 37 := by
  revert b; apply forall_uint8; decide +kernel

/-- Uppercase hex digit (`0-9A-F`). -/
def isUpperHex (c : UInt8) : Bool := isDigit c || (65 ≤ c && c ≤ 70)

theorem isUpperHex_hi (b : UInt8) : isUpperHex (hexUpper (b >>> 4)) = true := by
  revert b; apply forall_uint8; decide +kernel

theorem isUpperHex_lo (b : UInt8) : isUpperHex (hexUpper (b &&& 15)) = true := by
  revert b; apply forall_uint8; decide +kernel

theorem decode_triplet_append (b : UInt8) (rest : Bytes) :
    decode (triplet b ++ rest) = (b :: ·) <$> decode rest := by
  simp only [triplet, List.cons_append, List.nil_append, decode, hexVal_hexUpper_hi,
    hexVal_hexUpper_lo, nibbles_recombine]

theorem decode_cons_of_ne {b : UInt8} (hb : b ≠ 37) (rest : Bytes) :
    decode (b :: rest) = (b :: ·) <$> decode rest := by
  rw [decode.eq_def]; split <;> simp_all

/-- §2.1/§2.4: decoding inverts encoding whenever `%` itself is encoded. -/
theorem decode_encode (keep : UInt8 → Bool) (hk : keep 37 = false) (s : Bytes) :
    decode (encode keep s) = some s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    by_cases hb : keep b = true
    · have hne : b ≠ 37 := by rintro rfl; simp_all
      simp [encode, hb, decode_cons_of_ne hne, ih]
    · simp [encode, hb, decode_triplet_append, ih]

/-- §2.1/§2.4: every encoded output octet is kept, a `%`, or an uppercase hex
digit. -/
theorem encode_safe (keep : UInt8 → Bool) (s : Bytes) :
    ∀ c ∈ encode keep s, keep c = true ∨ c = 37 ∨ isUpperHex c = true := by
  induction s with
  | nil => simp [encode]
  | cons b rest ih =>
    intro c hc
    by_cases hb : keep b = true
    · simp only [encode, hb, ite_true, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact Or.inl hb
      · exact ih c hc
    · simp only [encode, hb, Bool.false_eq_true, ite_false, triplet, List.cons_append,
        List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (isUpperHex_hi b))
      · exact Or.inr (Or.inr (isUpperHex_lo b))
      · exact ih c hc

/-- §2.5: every octet outside `unreserved` percent-encoded. The input is the
already-encoded octets; converting text to UTF-8 first is the caller's step. -/
def encodeText (s : Bytes) : Bytes := encode isUnreserved s

theorem decode_encodeText (s : Bytes) : decode (encodeText s) = some s :=
  decode_encode _ (by decide) s

/-- ASCII letters lowercased outside percent triplets, whose hex digits are kept. -/
def lowerOutsideTriplets : Bytes → Bytes
  | 37 :: h :: l :: rest => 37 :: h :: l :: lowerOutsideTriplets rest
  | c :: rest => toLowerAscii c :: lowerOutsideTriplets rest
  | [] => []

/-- §6.2.2.1-§6.2.2.2 for a host (§3.2.2: case-insensitive): unreserved triplets
decoded, the other triplets' hex uppercased, letters lowercased. -/
def normalizeHost (h : Bytes) : Bytes := lowerOutsideTriplets (normalize h)

end Rfc3986Uri.Pct
