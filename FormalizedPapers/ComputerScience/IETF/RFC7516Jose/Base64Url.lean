/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Bytes

/-!
# base64url (RFC 4648 §5, as profiled by RFC 7515 §2)

The alphabet is Table 2 of RFC 4648. RFC 7515 §2 omits padding and forbids line breaks,
whitespace or other characters, so `decodeWith` rejects every octet outside the alphabet
(RFC 4648 §3.3). Rejecting non-zero pad bits is optional (RFC 4648 §3.5, MAY):
`decodeWith true` rejects them and `decodeWith false` ignores them. Groups of three octets
are 24-bit numbers split into four 6-bit values (RFC 4648 §4).
-/

namespace Jose.B64

/-- RFC 4648 Table 2: the character for a 6-bit value. -/
def char (v : Nat) : UInt8 :=
  if v < 26 then .ofNat (v + 65) else if v < 52 then .ofNat (v + 71)
  else if v < 62 then .ofNat (v - 4) else if v = 62 then 0x2d else 0x5f

/-- The 6-bit value of a base64url character; `none` outside the alphabet. -/
def value (c : UInt8) : Option Nat :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then some (c.toNat - 65)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then some (c.toNat - 71)
  else if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat + 4)
  else if c = 0x2d then some 62 else if c = 0x5f then some 63 else none

theorem value_char_fin : ∀ v : Fin 64, value (char v.val) = some v.val := by decide

theorem value_char {v : Nat} (h : v < 64) : value (char v) = some v :=
  value_char_fin ⟨v, h⟩

private def charValueOk (c : UInt8) : Bool :=
  match value c with
  | some v => decide (char v = c) && decide (v < 64)
  | none => true

private theorem char_value_all : ∀ c : Fin 256, charValueOk (UInt8.ofNat c.val) = true := by
  decide +kernel

theorem char_value {c : UInt8} {v : Nat} (h : value c = some v) : char v = c ∧ v < 64 := by
  have := char_value_all ⟨c.toNat, c.toNat_lt⟩
  simpa [charValueOk, UInt8.ofNat_toNat, h] using this

/-- RFC 7515 §2 base64url encoding: full groups give four characters, a final group of one
or two octets gives two or three characters, and no padding is written. -/
def encode : List UInt8 → List UInt8
  | a :: b :: c :: rest =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    char (n / 262144) :: char (n / 4096 % 64) :: char (n / 64 % 64) :: char (n % 64) :: encode rest
  | [a, b] =>
    let n := a.toNat * 65536 + b.toNat * 256
    [char (n / 262144), char (n / 4096 % 64), char (n / 64 % 64)]
  | [a] =>
    let n := a.toNat * 65536
    [char (n / 262144), char (n / 4096 % 64)]
  | [] => []

/-- Strict base64url decoding. `canonical` additionally rejects non-zero pad bits. -/
def decodeWith (canonical : Bool) : List UInt8 → Option (List UInt8)
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let v0 ← value c0
    let v1 ← value c1
    let v2 ← value c2
    let v3 ← value c3
    let n := v0 * 262144 + v1 * 4096 + v2 * 64 + v3
    let tail ← decodeWith canonical rest
    pure (.ofNat (n / 65536) :: .ofNat (n / 256 % 256) :: .ofNat (n % 256) :: tail)
  | [c0, c1, c2] => do
    let v0 ← value c0
    let v1 ← value c1
    let v2 ← value c2
    let n := v0 * 262144 + v1 * 4096 + v2 * 64
    if canonical ∧ n % 256 ≠ 0 then none else pure [.ofNat (n / 65536), .ofNat (n / 256 % 256)]
  | [c0, c1] => do
    let v0 ← value c0
    let v1 ← value c1
    let n := v0 * 262144 + v1 * 4096
    if canonical ∧ n % 65536 ≠ 0 then none else pure [.ofNat (n / 65536)]
  | [_] => none
  | [] => some []

/-- The strict reading: alphabet only, no padding, canonical pad bits. -/
abbrev decode : List UInt8 → Option (List UInt8) := decodeWith true

private theorem byte_eq {a : UInt8} {k : Nat} (h : k = a.toNat) : UInt8.ofNat k = a := by
  subst h; exact UInt8.ofNat_toNat

/-- Decoding inverts encoding, with or without the canonical pad-bit check. -/
theorem decodeWith_encode (canonical : Bool) (bs : List UInt8) :
    decodeWith canonical (encode bs) = some bs := by
  fun_induction encode bs with
  | case1 a b c rest n ih =>
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
    simp only [decodeWith, value_char (show n / 262144 < 64 by omega),
      value_char (show n / 4096 % 64 < 64 by omega), value_char (show n / 64 % 64 < 64 by omega),
      value_char (show n % 64 < 64 by omega), ih, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨byte_eq (by omega), byte_eq (by omega), byte_eq (by omega)⟩
  | case2 a b n =>
    have ha := a.toNat_lt; have hb := b.toNat_lt
    simp only [decodeWith, value_char (show n / 262144 < 64 by omega),
      value_char (show n / 4096 % 64 < 64 by omega), value_char (show n / 64 % 64 < 64 by omega),
      Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i hc; exact absurd hc.2 (by omega)
    · simp only [Option.pure_def, Option.some.injEq, List.cons.injEq, and_true]
      exact ⟨byte_eq (by omega), byte_eq (by omega)⟩
  | case3 a n =>
    have ha := a.toNat_lt
    simp only [decodeWith, value_char (show n / 262144 < 64 by omega),
      value_char (show n / 4096 % 64 < 64 by omega), Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i hc; exact absurd hc.2 (by omega)
    · simp only [Option.pure_def, Option.some.injEq, List.cons.injEq, and_true]
      exact byte_eq (by omega)
  | case4 => rfl

/-- Every character of an encoding is an alphabet character. -/
theorem mem_encode {c : UInt8} {bs : List UInt8} (h : c ∈ encode bs) :
    ∃ v, v < 64 ∧ char v = c := by
  fun_induction encode bs with
  | case1 a b c' tl n ih =>
    have := a.toNat_lt; have := b.toNat_lt; have := c'.toNat_lt
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
    · exact ih h
  | case2 a b n =>
    have := a.toNat_lt; have := b.toNat_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
  | case3 a n =>
    have := a.toNat_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
  | case4 => simp at h

end Jose.B64

namespace Jose.B64

/-- Canonical uniqueness: a string accepted by the strict decoder is the encoding of its
result, so no second spelling of the same octets is accepted. -/
theorem encode_decode {s bs : List UInt8} (h : decode s = some bs) : encode bs = s := by
  fun_induction decodeWith true s generalizing bs with
  | case1 c0 c1 c2 c3 rest ih =>
    simp only [decodeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v0, h0, v1, h1, v2, h2, v3, h3, tail, ht, rfl⟩ := h
    obtain ⟨e0, l0⟩ := char_value h0
    obtain ⟨e1, l1⟩ := char_value h1
    obtain ⟨e2, l2⟩ := char_value h2
    obtain ⟨e3, l3⟩ := char_value h3
    simp only [encode, ih ht, UInt8.toNat_ofNat', Nat.reducePow, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← e0]; congr 1; omega
    · rw [← e1]; congr 1; omega
    · rw [← e2]; congr 1; omega
    · rw [← e3]; congr 1; omega
  | case2 c0 c1 c2 =>
    simp only [decodeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v0, h0, v1, h1, v2, h2, h⟩ := h
    split at h
    · simp at h
    · rename_i hc
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨e0, l0⟩ := char_value h0
      obtain ⟨e1, l1⟩ := char_value h1
      obtain ⟨e2, l2⟩ := char_value h2
      have hc : (v0 * 262144 + v1 * 4096 + v2 * 64) % 256 = 0 := by
        simpa using hc
      simp only [encode, UInt8.toNat_ofNat', Nat.reducePow, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [← e0]; congr 1; omega
      · rw [← e1]; congr 1; omega
      · rw [← e2]; congr 1; omega
  | case3 c0 c1 =>
    simp only [decodeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v0, h0, v1, h1, h⟩ := h
    split at h
    · simp at h
    · rename_i hc
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨e0, l0⟩ := char_value h0
      obtain ⟨e1, l1⟩ := char_value h1
      have hc : (v0 * 262144 + v1 * 4096) % 65536 = 0 := by
        simpa using hc
      simp only [encode, UInt8.toNat_ofNat', Nat.reducePow, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · rw [← e0]; congr 1; omega
      · rw [← e1]; congr 1; omega
  | case4 c => simp [decodeWith] at h
  | case5 => simp only [decodeWith, Option.some.injEq] at h; subst h; rfl

private theorem char_ne_fin : ∀ v : Fin 64, char v.val ≠ 0x2e ∧ char v.val ≠ 0x3a := by decide

private theorem ne_char {c : UInt8} (hc : c = 0x2e ∨ c = 0x3a) {v : Nat} (h : v < 64) :
    c ≠ char v := by
  rcases hc with rfl | rfl
  · exact fun e => (char_ne_fin ⟨v, h⟩).1 e.symm
  · exact fun e => (char_ne_fin ⟨v, h⟩).2 e.symm

/-- No base64url character is a period or a colon. -/
theorem not_mem_encode {c : UInt8} (hc : c = 0x2e ∨ c = 0x3a) (bs : List UInt8) :
    c ∉ encode bs := by
  fun_induction encode bs with
  | case1 a b c' tl n ih =>
    have := a.toNat_lt; have := b.toNat_lt; have := c'.toNat_lt
    simp only [List.mem_cons, not_or]
    exact ⟨ne_char hc (by omega), ne_char hc (by omega), ne_char hc (by omega),
      ne_char hc (by omega), ih⟩
  | case2 a b n =>
    have := a.toNat_lt; have := b.toNat_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨ne_char hc (by omega), ne_char hc (by omega), ne_char hc (by omega)⟩
  | case3 a n =>
    have := a.toNat_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨ne_char hc (by omega), ne_char hc (by omega)⟩
  | case4 => simp

end Jose.B64
