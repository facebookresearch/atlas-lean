/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Bits
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Spec.Utf8
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Model.Unicode
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Tactic

/-!
# folly UTF-8 against RFC 3629

* `toUtf8_scalar`: `unicode_code_point_to_utf8` is the §3 encoding of every scalar value.
  `toUtf8_eq` gives its bit layout up to U+10FFFF: a surrogate gets a 3-byte sequence that is not
  UTF-8 (DU1), and above U+10FFFF the output is empty (`toUtf8_big`).
* `utf8ToCodePoint_eq`: the throwing decoder equals the §4 ABNF on every byte sequence.
-/

namespace FollyCodec.Relation.Utf8

open Spec.Utf8 Model.Unicode

theorem or_add (a x k : Nat) (h : x < 2 ^ k) : a * 2 ^ k ||| x = a * 2 ^ k + x := by
  rw [← shl_or a x k h, Nat.shiftLeft_eq]

theorem and_63' (x : Nat) : 0x3f &&& x = x % 64 := by rw [Nat.and_comm]; exact and_63 x

/-- `unicode_code_point_to_utf8` computes the §3 bit layout for every code point up to
U+10FFFF, surrogates included. -/
theorem toUtf8_eq (c : Nat) (h : c ≤ 0x10FFFF) : toUtf8 c = Spec.Utf8.encode c := by
  unfold toUtf8 Spec.Utf8.encode
  by_cases c1 : c ≤ 0x7f
  · rw [ite_eq_left c1, ite_eq_left (show c < 0x80 by omega_nc)]
  rw [ite_eq_right c1, ite_eq_right (show ¬ c < 0x80 by omega_nc)]
  by_cases c2 : c ≤ 0x7FF
  · rw [ite_eq_left c2, ite_eq_left (show c < 0x800 by omega_nc), Nat.shiftRight_eq_div_pow, and_63',
      show (0xC0 : Nat) = 3 * 2 ^ 6 from rfl, or_add _ _ _ (by omega_nc),
      show (0x80 : Nat) = 2 * 2 ^ 6 from rfl, or_add _ _ _ (by omega_nc)]
  rw [ite_eq_right c2, ite_eq_right (show ¬ c < 0x800 by omega_nc)]
  by_cases c3 : c ≤ 0xFFFF
  · rw [ite_eq_left c3, ite_eq_left (show c < 0x10000 by omega_nc), Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,
      and_63', and_63', show (0xE0 : Nat) = 14 * 2 ^ 4 from rfl, or_add _ _ _ (by omega_nc),
      show (0x80 : Nat) = 2 * 2 ^ 6 from rfl, or_add _ _ _ (by omega_nc), or_add _ _ _ (by omega_nc)]
  rw [ite_eq_right c3, ite_eq_right (show ¬ c < 0x10000 by omega_nc), ite_eq_left h, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, and_63', and_63', and_63', show (0xF0 : Nat) = 30 * 2 ^ 3 from rfl,
    or_add _ _ _ (by omega_nc), show (0x80 : Nat) = 2 * 2 ^ 6 from rfl, or_add _ _ _ (by omega_nc),
    or_add _ _ _ (by omega_nc), or_add _ _ _ (by omega_nc)]

/-- DU1: the encoder writes the three-byte pattern for a surrogate, which §4 rejects. -/
theorem du1_surrogate :
    toUtf8 0xD800 = [0xED, 0xA0, 0x80] ∧ encodeChar 0xD800 = none ∧
      decode1 [0xED, 0xA0, 0x80] = none := by
  decide

/-- Above U+10FFFF the encoder writes nothing. -/
theorem toUtf8_big (c : Nat) (h : 0x10FFFF < c) : toUtf8 c = [] := by
  unfold toUtf8
  rw [ite_eq_right (show ¬ c ≤ 0x7f by omega_nc), ite_eq_right (show ¬ c ≤ 0x7FF by omega_nc),
    ite_eq_right (show ¬ c ≤ 0xFFFF by omega_nc), ite_eq_right (show ¬ c ≤ 0x10FFFF by omega_nc)]

/-- On every Unicode scalar value, `unicode_code_point_to_utf8` is the RFC 3629 encoding. -/
theorem toUtf8_scalar (c : Nat) (h : IsScalar c) : encodeChar c = some (toUtf8 c) := by
  unfold encodeChar
  rw [ite_eq_left h, toUtf8_eq c h.1]

/-! ## The decoder -/

theorem lead_ascii : ∀ x, x < 256 → ((x &&& 0x80) = 0 ↔ x < 0x80) := by decide +kernel
theorem lead_multi : ∀ x, x < 256 → ((x &&& 0xC0) = 0xC0 ↔ 0xC0 ≤ x) := by decide +kernel
theorem cont_iff : ∀ x, x < 256 → ((x &&& 0xC0) = 0x80 ↔ 0x80 ≤ x ∧ x ≤ 0xBF) := by
  decide +kernel
theorem shift2 : ∀ x, x < 256 → 0xC0 ≤ x → ((((((x <<< 1) % 256) <<< 1) % 256) &&& 0x80) = 0 ↔ x < 0xE0) := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem shift3 : ∀ x, x < 256 → 0xE0 ≤ x →
    ((((((((x <<< 1) % 256) <<< 1) % 256) <<< 1) % 256) &&& 0x80) = 0 ↔ x < 0xF0) := by
  decide
set_option maxRecDepth 8192 in
theorem shift4 : ∀ x, x < 256 → 0xF0 ≤ x →
    ((((((((((x <<< 1) % 256) <<< 1) % 256) <<< 1) % 256) <<< 1) % 256) &&& 0x80) = 0 ↔ x < 0xF8) := by
  decide

theorem acc6 (d t : Nat) : d <<< 6 ||| (t &&& 0x3F) = d * 64 + t % 64 := by
  rw [and_63, shl_or _ _ _ (Nat.mod_lt _ (by decide))]

theorem loop_nil (i fst d : Nat) : loop i fst d [] = none := rfl

theorem loop_cons (i fst d : Nat) (t : UInt8) (rest : List UInt8) (hi : 1 ≤ i) :
    loop i fst d (t :: rest) =
      if i = 4 then none
      else if (t.toNat &&& 0xC0) ≠ 0x80 then none
      else if (((fst <<< 1) % 256) &&& 0x80) = 0 then
        (if (d * 64 + t.toNat % 64) % 2 ^ (if i = 1 then 11 else if i = 2 then 16 else 21) ≤
            bitMask (i - 1) then none
        else if i = 2 ∧ 0xD800 ≤ (d * 64 + t.toNat % 64) % 2 ^ (if i = 1 then 11 else if i = 2 then 16 else 21) ∧
            (d * 64 + t.toNat % 64) % 2 ^ (if i = 1 then 11 else if i = 2 then 16 else 21) ≤ 0xDFFF then none
        else if (d * 64 + t.toNat % 64) % 2 ^ (if i = 1 then 11 else if i = 2 then 16 else 21) > 0x10FFFF then none
        else some ((d * 64 + t.toNat % 64) % 2 ^ (if i = 1 then 11 else if i = 2 then 16 else 21), i + 1))
      else loop (i + 1) ((fst <<< 1) % 256) (d * 64 + t.toNat % 64) rest := by
  have hm : ∀ x, x &&& bitMask i = x % 2 ^ (if i = 1 then 11 else if i = 2 then 16 else 21) := by
    intro x
    match i, hi with
    | 1, _ => exact Nat.and_two_pow_sub_one_eq_mod x 11
    | 2, _ => exact Nat.and_two_pow_sub_one_eq_mod x 16
    | n + 3, _ => exact Nat.and_two_pow_sub_one_eq_mod x 21
  simp only [loop, acc6, hm]

theorem bad_cont {t : UInt8} (h : ¬ (0x80 ≤ t.toNat ∧ t.toNat ≤ 0xBF)) :
    ((t.toNat &&& 0xC0) ≠ 0x80) := fun e => h ((cont_iff _ t.toNat_lt).mp e)

theorem good_cont {t : UInt8} (h : 0x80 ≤ t.toNat ∧ t.toNat ≤ 0xBF) :
    ¬ ((t.toNat &&& 0xC0) ≠ 0x80) := fun e => e ((cont_iff _ t.toNat_lt).mpr h)

theorem lo_hi {x lo hi : Nat} (hlo : lo ≤ x) (hhi : x ≤ hi) (h1 : 0x80 ≤ lo) (h2 : hi ≤ 0xBF) :
    0x80 ≤ x ∧ x ≤ 0xBF := ⟨by omega_nc, by omega_nc⟩

theorem lo80 (_x : Nat) (a b : Nat) (ha : 0x80 ≤ a) (hb : 0x80 ≤ b) (c : Prop) [Decidable c] :
    0x80 ≤ (if c then a else b) := by split <;> omega_nc

theorem hiBF (a b : Nat) (ha : a ≤ 0xBF) (hb : b ≤ 0xBF) (c : Prop) [Decidable c] :
    (if c then a else b) ≤ 0xBF := by split <;> omega_nc

/-- A lead byte followed by a byte that is not `UTF8-tail` starts no `UTF8-char`. -/
theorem decode1_bad1 (b0 b1 : UInt8) (rest : List UInt8) (h0 : 0xC0 ≤ b0.toNat)
    (h1 : ¬ (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF)) : decode1 (b0 :: b1 :: rest) = none := by
  simp only [decode1]
  rw [ite_eq_right (by omega_nc)]
  by_cases l2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
  · rw [ite_eq_left l2]; exact ite_eq_right h1
  rw [ite_eq_right l2]
  by_cases l3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
  · rw [ite_eq_left l3]
    cases rest with
    | nil => rfl
    | cons b2 r =>
      exact ite_eq_right (fun hc => h1 ⟨Nat.le_trans (lo80 0 _ _ (by omega_nc) (by omega_nc) _) hc.1,
        Nat.le_trans hc.2.1 (hiBF _ _ (by omega_nc) (by omega_nc) _)⟩)
  rw [ite_eq_right l3]
  by_cases l4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
  · rw [ite_eq_left l4]
    match rest with
    | [] => rfl
    | [_] => rfl
    | b2 :: b3 :: r =>
      exact ite_eq_right (fun hc => h1 ⟨Nat.le_trans (lo80 0 _ _ (by omega_nc) (by omega_nc) _) hc.1,
        Nat.le_trans hc.2.1 (hiBF _ _ (by omega_nc) (by omega_nc) _)⟩)
  rw [ite_eq_right l4]

/-- The same for the third byte of a three- or four-byte form. -/
theorem decode1_bad2 (b0 b1 b2 : UInt8) (rest : List UInt8) (h0 : 0xE0 ≤ b0.toNat)
    (h2 : ¬ (0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF)) : decode1 (b0 :: b1 :: b2 :: rest) = none := by
  simp only [decode1]
  rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc)]
  by_cases l3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
  · rw [ite_eq_left l3]; exact ite_eq_right (fun hc => h2 hc.2.2)
  rw [ite_eq_right l3]
  by_cases l4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
  · rw [ite_eq_left l4]
    cases rest with
    | nil => rfl
    | cons b3 r => exact ite_eq_right (fun hc => h2 hc.2.2.1)
  rw [ite_eq_right l4]

/-- The same for the fourth byte of a four-byte form. -/
theorem decode1_bad3 (b0 b1 b2 b3 : UInt8) (rest : List UInt8) (h0 : 0xF0 ≤ b0.toNat)
    (h3 : ¬ (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF)) :
    decode1 (b0 :: b1 :: b2 :: b3 :: rest) = none := by
  simp only [decode1]
  rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_right (by omega_nc)]
  by_cases l4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
  · rw [ite_eq_left l4]; exact ite_eq_right (fun hc => h3 hc.2.2.2)
  rw [ite_eq_right l4]

/-- `utf8ToCodePoint(p, e, false)` returns exactly what the RFC 3629 §4 ABNF reads from the
start of every byte sequence, and throws exactly when the sequence does not start with a
well-formed `UTF8-char`. -/
theorem utf8ToCodePoint_eq (s : List UInt8) : utf8ToCodePoint s = decode1 s := by
  cases s with
  | nil => rfl
  | cons b0 rest =>
    have hx := b0.toNat_lt
    simp only [utf8ToCodePoint]
    by_cases a1 : b0.toNat < 0x80
    · rw [ite_eq_left ((lead_ascii _ hx).mpr a1), decode1_one _ _ (by omega_nc)]
    rw [ite_eq_right (fun h => a1 ((lead_ascii _ hx).mp h))]
    by_cases a2 : b0.toNat < 0xC0
    · rw [ite_eq_left (fun h => by have := (lead_multi _ hx).mp h; omega_nc)]
      simp only [decode1]
      rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_right (by omega_nc),
          ite_eq_right (by omega_nc)]
    rw [ite_eq_right (fun h => h ((lead_multi _ hx).mpr (by omega_nc)))]
    -- the lead byte announces 2, 3, 4 or more bytes
    have dlead : ∀ r, (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF → False) →
        (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF → False) → (0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 → False) →
        decode1 (b0 :: r) = none := by
      intro r n2 n3 n4
      simp only [decode1]
      rw [ite_eq_right (by omega_nc), ite_eq_right (fun h => n2 h), ite_eq_right (fun h => n3 h),
          ite_eq_right (fun h => n4 h)]
    match rest with
    | [] =>
      rw [loop_nil]; simp only [decode1]
      repeat' split
      all_goals first | rfl | omega_nc
    | b1 :: rest =>
      have hy := b1.toNat_lt
      by_cases t1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF
      · rw [loop_cons _ _ _ _ _ (by decide), ite_eq_right (show ¬ ((1 : Nat) = 4) by decide),
          ite_eq_right (good_cont t1)]
        by_cases a3 : b0.toNat < 0xE0
        · rw [ite_eq_left ((shift2 _ hx (by omega_nc)).mpr a3)]
          simp only [↓reduceIte, show bitMask 0 = 127 from rfl, show ¬ ((1 : Nat) = 2) by decide,
            false_and]
          by_cases ov : (b0.toNat * 64 + b1.toNat % 64) % 2 ^ 11 ≤ 127
          · rw [ite_eq_left ov, dlead _ (by omega_nc) (by omega_nc) (by omega_nc)]
          · rw [ite_eq_right ov, ite_eq_right (show ¬ ((b0.toNat * 64 + b1.toNat % 64) % 2 ^ 11 > 0x10FFFF) by
                omega_nc), decode1_two _ _ _ (by omega_nc) t1,
              show (b0.toNat * 64 + b1.toNat % 64) % 2 ^ 11 = (b0.toNat - 0xC0) * 64 +
                (b1.toNat - 0x80) by omega_nc]
        rw [ite_eq_right (fun h => a3 ((shift2 _ hx (by omega_nc)).mp h))]
        match rest with
        | [] =>
          rw [loop_nil]; simp only [decode1]
          repeat' split
          all_goals first | rfl | omega_nc
        | b2 :: rest =>
          have hz := b2.toNat_lt
          by_cases t2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF
          · rw [loop_cons _ _ _ _ _ (by decide), ite_eq_right (show ¬ ((2 : Nat) = 4) by decide),
              ite_eq_right (good_cont t2)]
            by_cases a4 : b0.toNat < 0xF0
            · rw [ite_eq_left ((shift3 _ hx (by omega_nc)).mpr a4)]
              simp only [↓reduceIte, show bitMask 1 = 2047 from rfl,
                show ¬ ((2 : Nat) = 1) by decide, true_and]
              by_cases ov : ((b0.toNat * 64 + b1.toNat % 64) * 64 + b2.toNat % 64) % 2 ^ 16 ≤ 2047
              · rw [ite_eq_left ov]
                by_cases h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
                · simp only [decode1]
                  rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_left h3, ite_eq_right]
                  intro ⟨hlo, _, _⟩; split at hlo <;> omega_nc
                · exact (dlead _ (by omega_nc) h3 (by omega_nc)).symm
              rw [ite_eq_right ov]
              by_cases sur : 0xD800 ≤ ((b0.toNat * 64 + b1.toNat % 64) * 64 + b2.toNat % 64) % 2 ^ 16 ∧
                  ((b0.toNat * 64 + b1.toNat % 64) * 64 + b2.toNat % 64) % 2 ^ 16 ≤ 0xDFFF
              · rw [ite_eq_left sur]
                simp only [decode1]
                rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_left (by omega_nc), ite_eq_right]
                intro ⟨_, hhi, _⟩; split at hhi <;> omega_nc
              · rw [ite_eq_right sur, ite_eq_right (show ¬ (((b0.toNat * 64 + b1.toNat % 64) * 64 +
                    b2.toNat % 64) % 2 ^ 16 > 0x10FFFF) by omega_nc), decode1_three _ _ _ _ (by omega_nc)
                  ⟨by split <;> omega_nc, by split <;> omega_nc⟩ t2,
                  show ((b0.toNat * 64 + b1.toNat % 64) * 64 + b2.toNat % 64) % 2 ^ 16 =
                    (b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80) by omega_nc]
            rw [ite_eq_right (fun h => a4 ((shift3 _ hx (by omega_nc)).mp h))]
            match rest with
            | [] =>
              rw [loop_nil]; simp only [decode1]
              repeat' split
              all_goals first | rfl | omega_nc
            | b3 :: rest =>
              have hw := b3.toNat_lt
              by_cases t3 : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF
              · rw [loop_cons _ _ _ _ _ (by decide),
                  ite_eq_right (show ¬ ((3 : Nat) = 4) by decide), ite_eq_right (good_cont t3)]
                by_cases a5 : b0.toNat < 0xF8
                · rw [ite_eq_left ((shift4 _ hx (by omega_nc)).mpr a5)]
                  simp only [↓reduceIte, show bitMask 2 = 65535 from rfl,
                    show ¬ ((3 : Nat) = 1) by decide, show ¬ ((3 : Nat) = 2) by decide, false_and]
                  by_cases ov : (((b0.toNat * 64 + b1.toNat % 64) * 64 + b2.toNat % 64) * 64 +
                      b3.toNat % 64) % 2 ^ 21 ≤ 65535
                  · rw [ite_eq_left ov]
                    by_cases h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
                    · simp only [decode1]
                      rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc),
                          ite_eq_right (by omega_nc), ite_eq_left h4, ite_eq_right]
                      intro ⟨hlo, _, _, _⟩; split at hlo <;> omega_nc
                    · exact (dlead _ (by omega_nc) (by omega_nc) h4).symm
                  rw [ite_eq_right ov]
                  by_cases big : (((b0.toNat * 64 + b1.toNat % 64) * 64 + b2.toNat % 64) * 64 +
                      b3.toNat % 64) % 2 ^ 21 > 0x10FFFF
                  · rw [ite_eq_left big]
                    by_cases h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
                    · simp only [decode1]
                      rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc),
                          ite_eq_right (by omega_nc), ite_eq_left h4, ite_eq_right]
                      intro ⟨_, hhi, _, _⟩; split at hhi <;> omega_nc
                    · exact (dlead _ (by omega_nc) (by omega_nc) h4).symm
                  · rw [ite_eq_right big, decode1_four _ _ _ _ _ (by omega_nc)
                      ⟨by split <;> omega_nc, by split <;> omega_nc⟩ t2 t3,
                      show (((b0.toNat * 64 + b1.toNat % 64) * 64 + b2.toNat % 64) * 64 +
                        b3.toNat % 64) % 2 ^ 21 = (b0.toNat - 0xF0) * 262144 +
                        (b1.toNat - 0x80) * 4096 + (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80) by
                        omega_nc]
                rw [ite_eq_right (fun h => a5 ((shift4 _ hx (by omega_nc)).mp h))]
                match rest with
                | [] => rw [loop_nil, dlead _ (by omega_nc) (by omega_nc) (by omega_nc)]
                | _ :: _ => rw [loop_cons _ _ _ _ _ (by decide), ite_eq_left rfl,
                    dlead _ (by omega_nc) (by omega_nc) (by omega_nc)]
              · rw [loop_cons _ _ _ _ _ (by decide), ite_eq_right (show ¬ ((3 : Nat) = 4) by decide),
                  ite_eq_left (bad_cont t3), decode1_bad3 _ _ _ _ _ (by omega_nc) t3]
          · rw [loop_cons _ _ _ _ _ (by decide), ite_eq_right (show ¬ ((2 : Nat) = 4) by decide),
              ite_eq_left (bad_cont t2), decode1_bad2 _ _ _ _ (by omega_nc) t2]
      · rw [loop_cons _ _ _ _ _ (by decide), ite_eq_right (show ¬ ((1 : Nat) = 4) by decide),
          ite_eq_left (bad_cont t1), decode1_bad1 _ _ _ (by omega_nc) t1]

end FollyCodec.Relation.Utf8
