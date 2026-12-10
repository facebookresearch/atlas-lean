/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# Percent-encoding of octets

An encoder with a caller-supplied keep predicate and a strict decoder for the percent
triplets of RFC 3986 §2.1. Encoding uses uppercase hex digits. Decoding accepts either
case and returns the original octets whenever the encoder escapes the percent octet.

Copied from the RFC 3986 URI formalization in formal-math.
-/

namespace Cslib.Encoding.PercentEncoding

@[expose] public section

/-- Read the value of an ASCII hex digit in either case. -/
def hexVal (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 65 ≤ c && c ≤ 70 then some (c - 55)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else none

/-- The uppercase ASCII hex digit for a nibble in the range 0 to 15. -/
def hexUpper (n : UInt8) : UInt8 := if n < 10 then n + 48 else n + 55

/-- The percent sign followed by the two uppercase hex digits for an octet. -/
def triplet (b : UInt8) : List UInt8 := [37, hexUpper (b >>> 4), hexUpper (b &&& 15)]

/-- Percent-encode every octet for which `keep` is false. -/
def encode (keep : UInt8 → Bool) : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if keep b then b :: encode keep rest else triplet b ++ encode keep rest

/-- Decode octets, rejecting a percent sign without two following ASCII hex digits. -/
def decode : List UInt8 → Option (List UInt8)
  | [] => some []
  | 37 :: h :: l :: rest =>
    match hexVal h, hexVal l with
    | some x, some y => (fun r => (x * 16 + y) :: r) <$> decode rest
    | _, _ => none
  | 37 :: _ => none
  | b :: rest => (b :: ·) <$> decode rest

/-- Test whether an octet is an ASCII digit or one of `A` through `F`. -/
def isUpperHex (c : UInt8) : Bool := (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 70)

end

private theorem forall_uint8 (P : UInt8 → Prop) (h : ∀ k < 256, P (UInt8.ofNat k)) : ∀ b, P b := by
  intro b
  have := h b.toNat b.toNat_lt
  simpa using this

private theorem nibbles_recombine (b : UInt8) : (b >>> 4) * 16 + (b &&& 15) = b := by
  revert b
  apply forall_uint8
  decide +kernel

public section

/-- Reading the encoded high nibble recovers that nibble. -/
theorem hexVal_hexUpper_hi (b : UInt8) : hexVal (hexUpper (b >>> 4)) = some (b >>> 4) := by
  revert b
  apply forall_uint8
  decide +kernel

/-- Reading the encoded low nibble recovers that nibble. -/
theorem hexVal_hexUpper_lo (b : UInt8) : hexVal (hexUpper (b &&& 15)) = some (b &&& 15) := by
  revert b
  apply forall_uint8
  decide +kernel

/-- The encoded high nibble cannot be a percent sign. -/
theorem hexUpper_hi_ne_pct (b : UInt8) : hexUpper (b >>> 4) ≠ 37 := by
  revert b
  apply forall_uint8
  decide +kernel

/-- The encoded high nibble is an uppercase hex digit. -/
theorem isUpperHex_hi (b : UInt8) : isUpperHex (hexUpper (b >>> 4)) = true := by
  revert b
  apply forall_uint8
  decide +kernel

/-- The encoded low nibble is an uppercase hex digit. -/
theorem isUpperHex_lo (b : UInt8) : isUpperHex (hexUpper (b &&& 15)) = true := by
  revert b
  apply forall_uint8
  decide +kernel

/-- Decoding a triplet followed by a suffix prepends its octet to the decoded suffix. -/
theorem decode_triplet_append (b : UInt8) (rest : List UInt8) :
    decode (triplet b ++ rest) = (b :: ·) <$> decode rest := by
  simp only [triplet, List.cons_append, List.nil_append, decode, hexVal_hexUpper_hi,
    hexVal_hexUpper_lo, nibbles_recombine]

/-- A leading octet other than the percent sign passes through decoding unchanged. -/
theorem decode_cons_of_ne {b : UInt8} (hb : b ≠ 37) (rest : List UInt8) :
    decode (b :: rest) = (b :: ·) <$> decode rest := by
  rw [decode.eq_def]
  split <;> simp_all

/-- Decoding inverts encoding whenever the percent octet itself is encoded. -/
theorem decode_encode (keep : UInt8 → Bool) (hk : keep 37 = false) (s : List UInt8) :
    decode (encode keep s) = some s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    by_cases hb : keep b = true
    · have hne : b ≠ 37 := by
        rintro rfl
        simp_all
      simp [encode, hb, decode_cons_of_ne hne, ih]
    · simp [encode, hb, decode_triplet_append, ih]

/-- Every encoded output octet is kept, a percent sign, or an uppercase hex digit. -/
theorem encode_safe (keep : UInt8 → Bool) (s : List UInt8) :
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

end

end Cslib.Encoding.PercentEncoding
