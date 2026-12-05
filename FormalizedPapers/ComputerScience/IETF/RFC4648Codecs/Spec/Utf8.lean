/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Tactic
/-!
# RFC 3629: UTF-8

Written from the RFC text. §3 defines the encoding of a character number; §4 gives the ABNF
of well-formed byte sequences. `decode1_encode` and `encode_of_decode1` prove that the ABNF
accepts exactly the §3 encodings of Unicode scalar values (no surrogates, at most U+10FFFF,
shortest form only).
-/

namespace FollyCodec.Spec.Utf8

/-- A character number UTF-8 may encode: at most U+10FFFF and outside the surrogates
U+D800..U+DFFF (§3). -/
def IsScalar (c : Nat) : Prop := c ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)

/-- Decidability, scoped to `FollyCodec.Spec.Utf8`. -/
scoped instance (c : Nat) : Decidable (IsScalar c) := inferInstanceAs (Decidable (_ ∧ _))

/-- §3: the bit layout of the shortest form of a character number. UTF-8 encodes only scalar
values; `encodeChar` is the encoding itself. -/
def encode (c : Nat) : List UInt8 :=
  if c < 0x80 then [UInt8.ofNat c]
  else if c < 0x800 then [UInt8.ofNat (0xC0 + c / 64), UInt8.ofNat (0x80 + c % 64)]
  else if c < 0x10000 then
    [UInt8.ofNat (0xE0 + c / 4096), UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]
  else
    [UInt8.ofNat (0xF0 + c / 262144), UInt8.ofNat (0x80 + c / 4096 % 64),
     UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]

/-- §3: the UTF-8 encoding of a character number; `none` for surrogates and numbers above
U+10FFFF, which UTF-8 does not encode. -/
def encodeChar (c : Nat) : Option (List UInt8) := if IsScalar c then some (encode c) else none

/-- `UTF8-tail = %x80-BF`. -/
def IsTail (b : UInt8) : Prop := 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF

/-- Decidability, scoped to `FollyCodec.Spec.Utf8`. -/
scoped instance (b : UInt8) : Decidable (IsTail b) := inferInstanceAs (Decidable (_ ∧ _))

/-- §4: the first `UTF8-char` of a byte sequence, as its character number and length; `none`
when the sequence does not start with one. The second octet's range depends on the first
(`%xE0 %xA0-BF`, `%xED %x80-9F`, `%xF0 %x90-BF`, `%xF4 %x80-8F`). -/
def decode1 : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b0 :: rest =>
    let x := b0.toNat
    if x ≤ 0x7F then some (x, 1)
    else if 0xC2 ≤ x ∧ x ≤ 0xDF then
      match rest with
      | b1 :: _ => if IsTail b1 then some ((x - 0xC0) * 64 + (b1.toNat - 0x80), 2) else none
      | _ => none
    else if 0xE0 ≤ x ∧ x ≤ 0xEF then
      match rest with
      | b1 :: b2 :: _ =>
        if (if x = 0xE0 then 0xA0 else 0x80) ≤ b1.toNat ∧
            b1.toNat ≤ (if x = 0xED then 0x9F else 0xBF) ∧ IsTail b2 then
          some ((x - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80), 3)
        else none
      | _ => none
    else if 0xF0 ≤ x ∧ x ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if (if x = 0xF0 then 0x90 else 0x80) ≤ b1.toNat ∧
            b1.toNat ≤ (if x = 0xF4 then 0x8F else 0xBF) ∧ IsTail b2 ∧ IsTail b3 then
          some ((x - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 + (b2.toNat - 0x80) * 64 +
            (b3.toNat - 0x80), 4)
        else none
      | _ => none
    else none

theorem ofNat_toNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem toNat_inj {a b : UInt8} (h : a.toNat = b.toNat) : a = b := UInt8.toNat_inj.mp h

theorem decode1_one (b0 : UInt8) (rest : List UInt8) (h : b0.toNat ≤ 0x7F) :
    decode1 (b0 :: rest) = some (b0.toNat, 1) := by
  simp [decode1, h]

theorem decode1_two (b0 b1 : UInt8) (rest : List UInt8) (h0 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF)
    (h1 : IsTail b1) : decode1 (b0 :: b1 :: rest) = some ((b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80), 2) := by
  simp only [decode1]
  rw [ite_eq_right (by omega_nc), ite_eq_left h0]
  simp [h1]

theorem decode1_three (b0 b1 b2 : UInt8) (rest : List UInt8)
    (h0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)
    (h1 : (if b0.toNat = 0xE0 then 0xA0 else 0x80) ≤ b1.toNat ∧
      b1.toNat ≤ (if b0.toNat = 0xED then 0x9F else 0xBF)) (h2 : IsTail b2) :
    decode1 (b0 :: b1 :: b2 :: rest) =
      some ((b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80), 3) := by
  simp only [decode1]
  rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_left h0, ite_eq_left ⟨h1.1, h1.2, h2⟩]

theorem decode1_four (b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (h0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)
    (h1 : (if b0.toNat = 0xF0 then 0x90 else 0x80) ≤ b1.toNat ∧
      b1.toNat ≤ (if b0.toNat = 0xF4 then 0x8F else 0xBF)) (h2 : IsTail b2) (h3 : IsTail b3) :
    decode1 (b0 :: b1 :: b2 :: b3 :: rest) =
      some ((b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 + (b2.toNat - 0x80) * 64 +
        (b3.toNat - 0x80), 4) := by
  simp only [decode1]
  rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_left h0,
    ite_eq_left ⟨h1.1, h1.2, h2, h3⟩]

/-- Every scalar value's encoding is a well-formed `UTF8-char` that decodes back. -/
theorem decode1_encode (c : Nat) (h : IsScalar c) (rest : List UInt8) :
    decode1 (encode c ++ rest) = some (c, (encode c).length) := by
  obtain ⟨h1, h2⟩ := h
  by_cases c1 : c < 0x80
  · have e : encode c = [UInt8.ofNat c] := by simp only [encode, c1, ↓reduceIte]
    rw [e, List.cons_append, List.nil_append, decode1_one _ _ (by rw [ofNat_toNat (by omega_nc)]; omega_nc),
      ofNat_toNat (by omega_nc)]
    rfl
  by_cases c2 : c < 0x800
  · have e : encode c = [UInt8.ofNat (0xC0 + c / 64), UInt8.ofNat (0x80 + c % 64)] := by
      simp [encode, c1, c2]
    have t0 := ofNat_toNat (n := 0xC0 + c / 64) (by omega_nc)
    have t1 := ofNat_toNat (n := 0x80 + c % 64) (by omega_nc)
    rw [e, List.cons_append, List.cons_append, List.nil_append,
      decode1_two _ _ _ (by rw [t0]; omega_nc) (by unfold IsTail; rw [t1]; omega_nc), t0, t1]
    simp only [List.length_cons, List.length_nil, Option.some.injEq, Prod.mk.injEq, and_true]
    omega_nc
  by_cases c3 : c < 0x10000
  · have e : encode c = [UInt8.ofNat (0xE0 + c / 4096), UInt8.ofNat (0x80 + c / 64 % 64),
        UInt8.ofNat (0x80 + c % 64)] := by simp only [encode, c1, c2, c3, ↓reduceIte]
    have t0 := ofNat_toNat (n := 0xE0 + c / 4096) (by omega_nc)
    have t1 := ofNat_toNat (n := 0x80 + c / 64 % 64) (by omega_nc)
    have t2 := ofNat_toNat (n := 0x80 + c % 64) (by omega_nc)
    rw [e, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      decode1_three _ _ _ _ (by rw [t0]; omega_nc)
        (by rw [t0, t1]; constructor <;> split <;> omega_nc) (by unfold IsTail; rw [t2]; omega_nc),
      t0, t1, t2]
    simp only [List.length_cons, List.length_nil, Option.some.injEq, Prod.mk.injEq, and_true]
    omega_nc
  · have e : encode c = [UInt8.ofNat (0xF0 + c / 262144), UInt8.ofNat (0x80 + c / 4096 % 64),
        UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)] := by
      simp only [encode, c1, c2, c3, ↓reduceIte]
    have t0 := ofNat_toNat (n := 0xF0 + c / 262144) (by omega_nc)
    have t1 := ofNat_toNat (n := 0x80 + c / 4096 % 64) (by omega_nc)
    have t2 := ofNat_toNat (n := 0x80 + c / 64 % 64) (by omega_nc)
    have t3 := ofNat_toNat (n := 0x80 + c % 64) (by omega_nc)
    rw [e, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append, decode1_four _ _ _ _ _ (by rw [t0]; omega_nc)
        (by rw [t0, t1]; constructor <;> split <;> omega_nc) (by unfold IsTail; rw [t2]; omega_nc)
        (by unfold IsTail; rw [t3]; omega_nc), t0, t1, t2, t3]
    simp only [List.length_cons, List.length_nil, Option.some.injEq, Prod.mk.injEq, and_true]
    omega_nc

/-- Every decoded `UTF8-char` is a scalar value in its shortest-form encoding. -/
theorem encode_of_decode1 (s : List UInt8) (c n : Nat) (h : decode1 s = some (c, n)) :
    IsScalar c ∧ s.take n = encode c := by
  cases s with
  | nil => simp only [decode1, reduceCtorEq] at h
  | cons b0 rest =>
    have hb0 := b0.toNat_lt
    by_cases x1 : b0.toNat ≤ 0x7F
    · rw [decode1_one _ _ x1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨by omega_nc, by omega_nc⟩, ?_⟩
      simp only [List.take_succ_cons, List.take_zero, encode, show b0.toNat < 0x80 by omega_nc,
        ↓reduceIte, List.cons.injEq, and_true]
      exact toNat_inj (by rw [ofNat_toNat (by omega_nc)])
    by_cases x2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
    · cases rest with
      | nil => simp only [decode1, x1, x2, ↓reduceIte, and_self, reduceCtorEq] at h
      | cons b1 rest' =>
        have hb1 := b1.toNat_lt
        by_cases ht : IsTail b1
        · rw [decode1_two _ _ _ x2 ht] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold IsTail at ht
          refine ⟨⟨by omega_nc, by omega_nc⟩, ?_⟩
          simp only [List.take_succ_cons, List.take_zero, encode]
          rw [ite_eq_right (by omega_nc), ite_eq_left (by omega_nc)]
          simp only [List.cons.injEq, and_true]
          constructor <;> apply toNat_inj <;> rw [ofNat_toNat (by omega_nc)] <;> omega_nc
        · simp only [decode1] at h
          rw [ite_eq_right x1, ite_eq_left x2, ite_eq_right ht] at h
          cases h
    by_cases x3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
    · match rest with
      | [] => simp only [decode1, x1, x2, x3, ↓reduceIte, and_self, reduceCtorEq] at h
      | [_] => simp only [decode1, x1, x2, x3, ↓reduceIte, and_self, reduceCtorEq] at h
      | b1 :: b2 :: rest' =>
        have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
        by_cases ht : ((if b0.toNat = 0xE0 then 0xA0 else 0x80) ≤ b1.toNat ∧
            b1.toNat ≤ (if b0.toNat = 0xED then 0x9F else 0xBF)) ∧ IsTail b2
        · rw [decode1_three _ _ _ _ x3 ht.1 ht.2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨⟨hlo, hhi⟩, ht2⟩ := ht
          unfold IsTail at ht2
          have hlo' : 0x80 ≤ b1.toNat ∧ (b0.toNat = 0xE0 → 0xA0 ≤ b1.toNat) := by
            constructor
            · split at hlo <;> omega_nc
            · intro he; rw [ite_eq_left he] at hlo; exact hlo
          have hhi' : b1.toNat ≤ 0xBF ∧ (b0.toNat = 0xED → b1.toNat ≤ 0x9F) := by
            constructor
            · split at hhi <;> omega_nc
            · intro he; rw [ite_eq_left he] at hhi; exact hhi
          refine ⟨⟨by omega_nc, by omega_nc⟩, ?_⟩
          simp only [List.take_succ_cons, List.take_zero, encode]
          rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_left (by omega_nc)]
          simp only [List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_⟩ <;> apply toNat_inj <;> rw [ofNat_toNat (by omega_nc)] <;> omega_nc
        · simp only [decode1] at h
          rw [ite_eq_right x1, ite_eq_right (by omega_nc), ite_eq_left x3, ite_eq_right (by
            intro hc; exact ht ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩)] at h
          cases h
    by_cases x4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
    · match rest with
      | [] => simp only [decode1, x1, x2, x3, x4, ↓reduceIte, and_self, reduceCtorEq] at h
      | [_] => simp only [decode1, x1, x2, x3, x4, ↓reduceIte, and_self, reduceCtorEq] at h
      | [_, _] => simp only [decode1, x1, x2, x3, x4, ↓reduceIte, and_self, reduceCtorEq] at h
      | b1 :: b2 :: b3 :: rest' =>
        have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
        by_cases ht : ((if b0.toNat = 0xF0 then 0x90 else 0x80) ≤ b1.toNat ∧
            b1.toNat ≤ (if b0.toNat = 0xF4 then 0x8F else 0xBF)) ∧ IsTail b2 ∧ IsTail b3
        · rw [decode1_four _ _ _ _ _ x4 ht.1 ht.2.1 ht.2.2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨⟨hlo, hhi⟩, ht2, ht3⟩ := ht
          unfold IsTail at ht2 ht3
          have hlo' : 0x80 ≤ b1.toNat ∧ (b0.toNat = 0xF0 → 0x90 ≤ b1.toNat) := by
            constructor
            · split at hlo <;> omega_nc
            · intro he; rw [ite_eq_left he] at hlo; exact hlo
          have hhi' : b1.toNat ≤ 0xBF ∧ (b0.toNat = 0xF4 → b1.toNat ≤ 0x8F) := by
            constructor
            · split at hhi <;> omega_nc
            · intro he; rw [ite_eq_left he] at hhi; exact hhi
          refine ⟨⟨by omega_nc, by omega_nc⟩, ?_⟩
          simp only [List.take_succ_cons, List.take_zero, encode]
          rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_right (by omega_nc)]
          simp only [List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> apply toNat_inj <;> rw [ofNat_toNat (by omega_nc)] <;> omega_nc
        · simp only [decode1] at h
          rw [ite_eq_right x1, ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_left x4, ite_eq_right (by
            intro hc; exact ht ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2⟩)] at h
          cases h
    · simp only [decode1] at h
      rw [ite_eq_right x1, ite_eq_right x2, ite_eq_right x3, ite_eq_right x4] at h
      cases h

end FollyCodec.Spec.Utf8
