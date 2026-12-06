/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Tactic
import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Base64Url
/-!
# RFC 4648 §4 and §5: base64 and base64url

Written from the RFC text. Octets are `UInt8`; encoded text is a list of ASCII codes.
`encode α padding` is §4 (with Table 1 or Table 2); `decode α padding` is the strict decoder:
it rejects characters outside the alphabet (§3.3), requires padding exactly when `padding`
(§3.2), and rejects nonzero pad bits (§3.5). `decode_encode` and `encode_decode` prove that it
accepts exactly the outputs of `encode`.
-/

namespace FollyCodec.Spec.Base64


/-- The two characters that differ between Table 1 (§4) and Table 2 (§5): values 62 and 63. -/
structure Alphabet where
  /-- The character for value 62. -/
  c62 : UInt8
  /-- The character for value 63. -/
  c63 : UInt8
deriving DecidableEq

/-- RFC 4648 §4, Table 1: `+` and `/`. -/
def std : Alphabet := ⟨43, 47⟩

/-- RFC 4648 §5, Table 2: `-` and `_`. -/
def url : Alphabet := ⟨45, 95⟩

/-- The pad character `=`. -/
def pad : UInt8 := 61

/-- Tables 1 and 2: the character of a 6-bit value: `A`-`Z`, `a`-`z`, `0`-`9`, then values 62
and 63. -/
def Alphabet.sym (α : Alphabet) (v : Nat) : UInt8 :=
  if v < 26 then UInt8.ofNat (65 + v)
  else if v < 52 then UInt8.ofNat (97 + (v - 26))
  else if v < 62 then UInt8.ofNat (48 + (v - 52))
  else if v = 62 then α.c62 else α.c63

/-- The inverse of the table: the value of a character, `none` outside the alphabet.
It inverts `sym` only for a valid alphabet (`Alphabet.Valid`): with a repeated
symbol the first value wins. -/
def Alphabet.val (α : Alphabet) (c : UInt8) : Option Nat :=
  (List.range 64).find? (fun v => decide (α.sym v = c))

/-- The four characters of a 24-bit group, most significant 6 bits first (§4). -/
def quad (α : Alphabet) (n : Nat) : List UInt8 :=
  [α.sym (n / 262144 % 64), α.sym (n / 4096 % 64), α.sym (n / 64 % 64), α.sym (n % 64)]

/-- §4 encoding. A final group of one or two octets is extended with zero bits on the right to
whole 6-bit groups, which are the first two or three characters of `quad`; with `padding` the
group is completed with `=` (§4 cases (2) and (3)). Without `padding` this is the unpadded form
that §3.2 lets a referring specification choose. -/
def encode (α : Alphabet) (padding : Bool) : List UInt8 → List UInt8
  | a :: b :: c :: rest =>
    quad α (a.toNat * 65536 + b.toNat * 256 + c.toNat) ++ encode α padding rest
  | [a, b] => (quad α (a.toNat * 65536 + b.toNat * 256)).take 3 ++ (if padding then [pad] else [])
  | [a] => (quad α (a.toNat * 65536)).take 2 ++ (if padding then [pad, pad] else [])
  | [] => []

/-- The 24-bit value of four 6-bit values. -/
def join (a b c d : Nat) : Nat := a * 262144 + b * 4096 + c * 64 + d

/-- The three octets of a 24-bit value. -/
def octets (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]

/-- A full group of four characters. -/
def decodeQuad (α : Alphabet) (c0 c1 c2 c3 : UInt8) : Option (List UInt8) := do
  let a ← α.val c0
  let b ← α.val c1
  let c ← α.val c2
  let d ← α.val c3
  pure (octets (join a b c d))

/-- A final group of two or three characters carries one or two octets; the bits past them
must be zero (§3.5). -/
def decodeFinal (α : Alphabet) : List UInt8 → Option (List UInt8)
  | [c0, c1] => do
    let a ← α.val c0
    let b ← α.val c1
    if b % 16 = 0 then pure ((octets (join a b 0 0)).take 1) else none
  | [c0, c1, c2] => do
    let a ← α.val c0
    let b ← α.val c1
    let c ← α.val c2
    if c % 4 = 0 then pure ((octets (join a b c 0)).take 2) else none
  | _ => none

/-- Strict decoding (§3.2, §3.3, §3.5, §4). -/
def decode (α : Alphabet) (padding : Bool) : List UInt8 → Option (List UInt8)
  | [] => some []
  | [c0, c1] => if padding then none else decodeFinal α [c0, c1]
  | [c0, c1, c2] => if padding then none else decodeFinal α [c0, c1, c2]
  | [c0, c1, c2, c3] =>
    if padding && decide (c2 = pad) && decide (c3 = pad) then decodeFinal α [c0, c1]
    else if padding && decide (c3 = pad) then decodeFinal α [c0, c1, c2]
    else decodeQuad α c0 c1 c2 c3
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest => do
    let q ← decodeQuad α c0 c1 c2 c3
    let r ← decode α padding (c4 :: rest)
    pure (q ++ r)
  | _ => none

/-- The table is a bijection between `[0, 64)` and the alphabet, and `=` is not in it. -/
def Alphabet.Valid (α : Alphabet) : Prop :=
  (∀ v, v < 64 → α.val (α.sym v) = some v) ∧ α.val pad = none

theorem std_valid : std.Valid := by
  refine ⟨?_, by decide⟩
  intro v hv
  have : ∀ v, v < 64 → std.val (std.sym v) = some v := by decide
  exact this v hv

theorem url_valid : url.Valid := by
  refine ⟨?_, by decide⟩
  intro v hv
  have : ∀ v, v < 64 → url.val (url.sym v) = some v := by decide
  exact this v hv

theorem val_some {α : Alphabet} {c : UInt8} {v : Nat} (h : α.val c = some v) :
    v < 64 ∧ α.sym v = c := by
  unfold Alphabet.val at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨List.mem_range.mp hm, of_decide_eq_true hp⟩

theorem sym_ne_pad {α : Alphabet} (hα : α.Valid) {v : Nat} (hv : v < 64) : α.sym v ≠ pad := by
  intro h
  have := hα.1 v hv
  rw [h, hα.2] at this
  cases this

theorem octets_join {a b c : UInt8} :
    octets (join ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 262144 % 64)
      ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 4096 % 64)
      ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64 % 64)
      ((a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64)) = [a, b, c] := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  simp only [octets, join, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc)] <;> omega_nc

theorem decodeQuad_quad {α : Alphabet} (hα : α.Valid) (a b c : UInt8) :
    decodeQuad α (α.sym ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 262144 % 64))
      (α.sym ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 4096 % 64))
      (α.sym ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64 % 64))
      (α.sym ((a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64)) = some [a, b, c] := by
  simp only [decodeQuad, hα.1 _ (Nat.mod_lt _ (by decide)), Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, octets_join]

theorem decodeFinal_two {α : Alphabet} (hα : α.Valid) (a b : UInt8) :
    decodeFinal α ((quad α (a.toNat * 65536 + b.toNat * 256)).take 3) = some [a, b] := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [quad, List.take_succ_cons, List.take_zero, decodeFinal,
    hα.1 _ (Nat.mod_lt _ (by decide)), Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left (by omega_nc)]
  simp only [octets, join, List.take_succ_cons, List.take_zero, Option.some.injEq,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc)] <;> omega_nc

theorem decodeFinal_one {α : Alphabet} (hα : α.Valid) (a : UInt8) :
    decodeFinal α ((quad α (a.toNat * 65536)).take 2) = some [a] := by
  have ha := a.toNat_lt
  simp only [quad, List.take_succ_cons, List.take_zero, decodeFinal,
    hα.1 _ (Nat.mod_lt _ (by decide)), Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left (by omega_nc)]
  simp only [octets, join, List.take_succ_cons, List.take_zero, Option.some.injEq,
    List.cons.injEq, and_true]
  apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc)]; omega_nc

theorem length_encode_pos (α : Alphabet) (p : Bool) {bs : List UInt8} (h : bs ≠ []) :
    2 ≤ (encode α p bs).length := by
  match bs, h with
  | _ :: _ :: _ :: _, _ => simp [encode, quad]
  | [_, _], _ => simp [encode, quad]
  | [_], _ => simp [encode, quad]

/-- Decoding inverts encoding for a valid alphabet (`Alphabet.Valid`). -/
theorem decode_encode {α : Alphabet} (hα : α.Valid) (p : Bool) :
    ∀ bs, decode α p (encode α p bs) = some bs
  | [] => rfl
  | [a] => by
    cases p
    · simp only [encode, quad, List.take_succ_cons, List.take_zero, Bool.false_eq_true,
        ↓reduceIte, List.append_nil, decode]
      exact decodeFinal_one hα a
    · simp only [encode, quad, List.take_succ_cons, List.take_zero, ↓reduceIte, List.cons_append,
        List.nil_append, decode, decide_true, Bool.and_self]
      exact decodeFinal_one hα a
  | [a, b] => by
    have h2 := sym_ne_pad hα (v := (a.toNat * 65536 + b.toNat * 256) / 64 % 64)
      (Nat.mod_lt _ (by decide))
    cases p
    · simp only [encode, quad, List.take_succ_cons, List.take_zero, Bool.false_eq_true,
        ↓reduceIte, List.append_nil, decode]
      exact decodeFinal_two hα a b
    · simp only [encode, quad, List.take_succ_cons, List.take_zero, ↓reduceIte, List.cons_append,
        List.nil_append, decode, decide_true, Bool.and_true, Bool.true_and,
        decide_eq_false h2, Bool.false_eq_true]
      exact decodeFinal_two hα a b
  | a :: b :: c :: rest => by
    have h2 := sym_ne_pad hα (v := (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64 % 64)
      (Nat.mod_lt _ (by decide))
    have h3 := sym_ne_pad hα (v := (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64)
      (Nat.mod_lt _ (by decide))
    have ih := decode_encode hα p rest
    cases rest with
    | nil =>
      simp only [encode, quad, List.append_nil, decode,
        decide_eq_false h2, decide_eq_false h3, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      exact decodeQuad_quad hα a b c
    | cons d rest' =>
      obtain ⟨x0, x1, xs, hx⟩ : ∃ x0 x1 xs, encode α p (d :: rest') = x0 :: x1 :: xs := by
        have := length_encode_pos α p (bs := d :: rest') (List.cons_ne_nil _ _)
        match encode α p (d :: rest'), this with
        | x0 :: x1 :: xs, _ => exact ⟨x0, x1, xs, rfl⟩
      simp only [encode, quad, List.cons_append, List.nil_append] at hx ⊢
      rw [hx]
      simp only [decode, decodeQuad_quad hα a b c, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
      rw [← hx, ih]
      rfl

theorem of_decodeQuad {α : Alphabet} {c0 c1 c2 c3 : UInt8} {q : List UInt8}
    (h : decodeQuad α c0 c1 c2 c3 = some q) :
    ∃ a b c : UInt8, q = [a, b, c] ∧
      quad α (a.toNat * 65536 + b.toNat * 256 + c.toNat) = [c0, c1, c2, c3] := by
  simp only [decodeQuad, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨a, h0, b, h1, c, h2, d, h3, rfl⟩ := h
  obtain ⟨ha, rfl⟩ := val_some h0
  obtain ⟨hb, rfl⟩ := val_some h1
  obtain ⟨hc, rfl⟩ := val_some h2
  obtain ⟨hd, rfl⟩ := val_some h3
  refine ⟨_, _, _, rfl, ?_⟩
  simp only [join, quad]
  rw [UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc), UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc), UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc)]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega_nc

theorem of_decodeFinal2 {α : Alphabet} {c0 c1 : UInt8} {q : List UInt8}
    (h : decodeFinal α [c0, c1] = some q) :
    ∃ a : UInt8, q = [a] ∧ (quad α (a.toNat * 65536)).take 2 = [c0, c1] := by
  simp only [decodeFinal, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, h0, b, h1, h⟩ := h
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha, rfl⟩ := val_some h0
    obtain ⟨hb64, rfl⟩ := val_some h1
    refine ⟨_, rfl, ?_⟩
    simp only [join, List.take_succ_cons, List.take_zero, quad, List.cons.injEq,
      and_true]
    rw [UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc)]
    constructor <;> congr 1 <;> omega_nc
  · cases h

theorem of_decodeFinal3 {α : Alphabet} {c0 c1 c2 : UInt8} {q : List UInt8}
    (h : decodeFinal α [c0, c1, c2] = some q) :
    ∃ a b : UInt8, q = [a, b] ∧
      (quad α (a.toNat * 65536 + b.toNat * 256)).take 3 = [c0, c1, c2] := by
  simp only [decodeFinal, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, h0, b, h1, c, h2, h⟩ := h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha, rfl⟩ := val_some h0
    obtain ⟨hb, rfl⟩ := val_some h1
    obtain ⟨hc64, rfl⟩ := val_some h2
    refine ⟨_, _, rfl, ?_⟩
    simp only [join, List.take_succ_cons, List.take_zero, quad, List.cons.injEq,
      and_true]
    rw [UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc), UInt8.toNat_ofNat_of_lt' (show _ < 256 from by omega_nc)]
    refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega_nc
  · cases h

/-- Every accepted string is the encoding of its result: `decode` is canonical. -/
theorem encode_decode {α : Alphabet} (p : Bool) :
    ∀ (s : List UInt8) (bs : List UInt8), decode α p s = some bs → encode α p bs = s
  | [], bs, h => by simp only [decode, Option.some.injEq] at h; subst h; rfl
  | [c0, c1], bs, h => by
    cases p
    · simp only [decode, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a, rfl, ha⟩ := of_decodeFinal2 h
      simp [encode, ha]
    · simp [decode] at h
  | [c0, c1, c2], bs, h => by
    cases p
    · simp only [decode, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a, b, rfl, hab⟩ := of_decodeFinal3 h
      simp [encode, hab]
    · simp [decode] at h
  | [c0, c1, c2, c3], bs, h => by
    simp only [decode] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      obtain ⟨a, rfl, ha⟩ := of_decodeFinal2 h
      simp [encode, ha]
    · split at h
      · rename_i _ hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨a, b, rfl, hab⟩ := of_decodeFinal3 h
        simp [encode, hab]
      · obtain ⟨a, b, c, rfl, habc⟩ := of_decodeQuad h
        simp [encode, habc]
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest, bs, h => by
    simp only [decode, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨q, hq, r, hr, rfl⟩ := h
    obtain ⟨a, b, c, rfl, habc⟩ := of_decodeQuad hq
    have ih := encode_decode p (c4 :: rest) r hr
    simp only [List.cons_append, List.nil_append, encode, habc, ih]

/-! ## The RFC 7516 development's base64url

`Jose.B64` is unpadded base64url (RFC 7515 §2); with the URL alphabet and no padding, `encode`
is the same function. -/

private theorem url_sym_fin : ∀ v : Fin 64, url.sym v.val = Jose.B64.char v.val := by decide

/-- The URL alphabet's characters are the RFC 7516 development's `Jose.B64.char`. -/
theorem url_sym {v : Nat} (h : v < 64) : url.sym v = Jose.B64.char v := url_sym_fin ⟨v, h⟩

/-- `url_sym` on a remainder mod 64. -/
theorem url_sym_mod (x : Nat) : url.sym (x % 64) = Jose.B64.char (x % 64) :=
  url_sym (Nat.mod_lt _ (by decide))

/-- Unpadded base64url encoding is the RFC 7516 development's `Jose.B64.encode`. -/
theorem encode_url_eq_jose : ∀ bs : List UInt8, encode url false bs = Jose.B64.encode bs
  | a :: b :: c :: rest => by
    have ha : a.toNat < 256 := a.toNat_lt
    have hb : b.toNat < 256 := b.toNat_lt
    have hc : c.toNat < 256 := c.toNat_lt
    have h1 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 262144 < 64 := by omega
    rw [encode, Jose.B64.encode, encode_url_eq_jose rest]
    simp only [quad, List.cons_append, List.nil_append, url_sym_mod, Nat.mod_eq_of_lt h1, url_sym h1]
  | [a, b] => by
    have ha : a.toNat < 256 := a.toNat_lt
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : (a.toNat * 65536 + b.toNat * 256) / 262144 < 64 := by omega
    show (quad url (a.toNat * 65536 + b.toNat * 256)).take 3 ++ [] = _
    simp only [quad, List.append_nil, url_sym_mod, Nat.mod_eq_of_lt h1, url_sym h1]
    rfl
  | [a] => by
    have ha : a.toNat < 256 := a.toNat_lt
    have h1 : a.toNat * 65536 / 262144 < 64 := by omega
    show (quad url (a.toNat * 65536)).take 2 ++ [] = _
    simp only [quad, List.append_nil, url_sym_mod, Nat.mod_eq_of_lt h1, url_sym h1]
    rfl
  | [] => rfl

end FollyCodec.Spec.Base64
