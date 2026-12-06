/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Bits
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Spec.Base64
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Model.Base64
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Tactic

/-!
# folly base64 against RFC 4648

* `encode_std`, `encode_url`: the scalar encoders equal `Spec.encode` (padded base64, unpadded
  base64url).
* `decode_success`: `base64DecodeScalar` succeeds exactly on the strings the strict padded
  decoder accepts, with the same octets.
* `urlDecode_complete`: `base64URLDecodeScalar` accepts every strict encoding in either alphabet,
  padded or not; `FollyCodecTest.Base64` shows the strings it accepts beyond them.
* `decode_written`, `urlDecode_written`: the octets the decoders write, also on failure, fit the
  buffer that `base64Decode(std::string_view)` and `base64URLDecode(std::string_view)` allocate.
-/

namespace FollyCodec.Relation.Base64

open Spec.Base64 Model.Base64

theorem forall_uint8 {P : UInt8 → Prop} (h : ∀ n, n < 256 → P (UInt8.ofNat n)) : ∀ c, P c := by
  intro c
  have := h c.toNat c.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem cs_std : ∀ i, i < 64 → cs false i = std.sym i := by decide +kernel
theorem cs_url : ∀ i, i < 64 → cs true i = url.sym i := by decide +kernel

theorem decodeRule_eq : ∀ c, decodeRule c = (std.val c).getD kErr :=
  forall_uint8 (by decide +kernel)

/-- The URL table accepts both alphabets. -/
def uval (c : UInt8) : Option Nat := match url.val c with
  | some v => some v
  | none => std.val c

theorem urlDecodeRule_eq : ∀ c, urlDecodeRule c = (uval c).getD kErr :=
  forall_uint8 (by decide +kernel)

theorem tbl_sym_std : ∀ v, v < 64 → tbl false (std.sym v) = v := by decide +kernel
theorem tbl_sym_url : ∀ v, v < 64 → tbl true (url.sym v) = v := by decide +kernel
theorem tbl_sym_url_std : ∀ v, v < 64 → tbl true (std.sym v) = v := by decide +kernel

/-! ## Encoding -/

theorem bits_hi {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    a >>> 2 = (a * 65536 + b * 256 + c) / 262144 % 64 := by
  rw [Nat.shiftRight_eq_div_pow]; omega_nc

theorem bits_2 {a b c : Nat} (_ha : a < 256) (hb : b < 256) (hc : c < 256) :
    (a <<< 4 ||| b >>> 4) &&& 0x3f = (a * 65536 + b * 256 + c) / 4096 % 64 := by
  rw [and_63, Nat.shiftRight_eq_div_pow, shl_or _ _ _ (by omega_nc)]; omega_nc

theorem bits_3 {a b c : Nat} (_ha : a < 256) (_hb : b < 256) (hc : c < 256) :
    (b <<< 2 ||| c >>> 6) &&& 0x3f = (a * 65536 + b * 256 + c) / 64 % 64 := by
  rw [and_63, Nat.shiftRight_eq_div_pow, shl_or _ _ _ (by omega_nc)]; omega_nc

theorem bits_4 {a b c : Nat} (_ha : a < 256) (_hb : b < 256) (_hc : c < 256) :
    c &&& 0x3f = (a * 65536 + b * 256 + c) % 64 := by
  rw [and_63]; omega_nc

theorem encode_gen (isURL : Bool) (α : Alphabet) (hcs : ∀ i, i < 64 → cs isURL i = α.sym i) :
    ∀ bs, Model.Base64.encode isURL bs = Spec.Base64.encode α (!isURL) bs
  | [] => by simp [Model.Base64.encode, encodeTail, Spec.Base64.encode]
  | [a] => by
    have ha := a.toNat_lt
    have h1 := bits_hi ha (Nat.zero_lt_succ 255) (Nat.zero_lt_succ 255)
    have h2 : a.toNat <<< 4 &&& 0x3f = a.toNat * 65536 / 4096 % 64 := by
      rw [and_63, Nat.shiftLeft_eq]; omega_nc
    simp only [Nat.add_zero] at h1
    simp only [Model.Base64.encode, encodeTail, Spec.Base64.encode, quad, List.take_succ_cons,
      List.take_zero]
    rw [hcs _ (by rw [Nat.shiftRight_eq_div_pow]; omega_nc), hcs _ (by rw [and_63]; omega_nc), h1, h2]
    cases isURL <;> simp [pad]
  | [a, b] => by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    have h1 := bits_hi ha hb (Nat.zero_lt_succ 255)
    have h2 := bits_2 ha hb (Nat.zero_lt_succ 255)
    have h3 : b.toNat <<< 2 &&& 0x3f = (a.toNat * 65536 + b.toNat * 256) / 64 % 64 := by
      rw [and_63, Nat.shiftLeft_eq]; omega_nc
    simp only [Nat.add_zero] at h1 h2
    simp only [Model.Base64.encode, encodeTail, Spec.Base64.encode, quad, List.take_succ_cons,
      List.take_zero]
    rw [hcs _ (by rw [Nat.shiftRight_eq_div_pow]; omega_nc), hcs _ (by rw [and_63]; omega_nc),
      hcs _ (by rw [and_63]; omega_nc), h1, h2, h3]
    cases isURL <;> simp [pad]
  | a :: b :: c :: rest => by
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
    simp only [Model.Base64.encode, Spec.Base64.encode, quad]
    rw [hcs _ (by rw [Nat.shiftRight_eq_div_pow]; omega_nc), hcs _ (by rw [and_63]; omega_nc),
      hcs _ (by rw [and_63]; omega_nc), hcs _ (by rw [and_63]; omega_nc), bits_hi ha hb hc,
      bits_2 ha hb hc, bits_3 ha hb hc, bits_4 ha hb hc, encode_gen isURL α hcs rest]

/-- `base64EncodeScalar` is RFC 4648 §4 with padding. -/
theorem encode_std (bs : List UInt8) :
    Model.Base64.encode false bs = Spec.Base64.encode std true bs :=
  encode_gen false std cs_std bs

/-- `base64URLEncodeScalar` is RFC 4648 §5 without padding. -/
theorem encode_url (bs : List UInt8) :
    Model.Base64.encode true bs = Spec.Base64.encode url false bs :=
  encode_gen true url cs_url bs

/-! ## Arithmetic of the decoders -/

theorem pack_eq {a b c d : Nat} (_ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    pack a b c d = octets (join a b c d) := by
  simp only [pack, octets, join, Nat.shiftRight_eq_div_pow]
  rw [shl_or _ _ _ (by omega_nc), shl_or _ _ _ (by omega_nc), shl_or _ _ _ (by omega_nc)]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;> omega_nc

theorem octet0 {a b : Nat} (_ha : a < 64) (hb : b < 64) (c d : Nat) (hc : c < 64) (hd : d < 64) :
    UInt8.ofNat (a <<< 2 ||| b >>> 4) = (octets (join a b c d))[0]! := by
  simp only [octets, join, Nat.shiftRight_eq_div_pow, List.getElem!_cons_zero]
  rw [shl_or _ _ _ (by omega_nc)]
  apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega_nc

theorem octet1 {a b c : Nat} (_ha : a < 64) (_hb : b < 64) (hc : c < 64) (d : Nat) (hd : d < 64) :
    UInt8.ofNat (b <<< 4 ||| c >>> 2) = (octets (join a b c d))[1]! := by
  simp only [octets, join, Nat.shiftRight_eq_div_pow, List.getElem!_cons_succ,
    List.getElem!_cons_zero]
  rw [shl_or _ _ _ (by omega_nc)]
  apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega_nc

/-- Values of the decode tables: below 64, or the error marker. -/
def Good (x : Nat) : Prop := x < 64 ∨ x = kErr

theorem good_or {a b : Nat} (ha : Good a) (hb : Good b) :
    Good (a ||| b) ∧ (a ||| b < 64 ↔ a < 64 ∧ b < 64) := by
  unfold Good kErr at *
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · have := Nat.or_lt_two_pow (n := 6) ha hb; exact ⟨Or.inl this, by omega_nc⟩
  · rw [or_ff a (by omega_nc)]; exact ⟨Or.inr rfl, by omega_nc⟩
  · rw [ff_or b (by omega_nc)]; exact ⟨Or.inr rfl, by omega_nc⟩
  · rw [or_ff 255 (by omega_nc)]; exact ⟨Or.inr rfl, by omega_nc⟩

theorem good_getD (o : Option Nat) (h : ∀ v, o = some v → v < 64) : Good (o.getD kErr) := by
  cases o with
  | none => exact Or.inr rfl
  | some v => exact Or.inl (h v rfl)

theorem good_decodeRule (c : UInt8) : Good (decodeRule c) := by
  rw [decodeRule_eq]; exact good_getD _ (fun v h => (val_some h).1)

theorem good_urlDecodeRule (c : UInt8) : Good (urlDecodeRule c) := by
  rw [urlDecodeRule_eq]
  apply good_getD
  intro v h
  unfold uval at h
  split at h
  · cases h; exact (val_some (by assumption)).1
  · exact (val_some h).1

theorem good_tbl (isURL : Bool) (c : UInt8) : Good (tbl isURL c) := by
  cases isURL
  · exact good_decodeRule c
  · exact good_urlDecodeRule c

theorem decodeRule_lt {c : UInt8} (h : decodeRule c < 64) : std.val c = some (decodeRule c) := by
  rw [decodeRule_eq] at h ⊢
  cases hv : std.val c with
  | none => rw [hv] at h; simp [kErr] at h
  | some v => rfl

/-! ## The main loop -/

/-- Decoding `k` full groups with `decodeQuad`. -/
def quads (α : Alphabet) : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => some []
  | k + 1, c0 :: c1 :: c2 :: c3 :: rest => do
    let q ← decodeQuad α c0 c1 c2 c3
    let r ← quads α k rest
    pure (q ++ r)
  | _ + 1, _ => none

theorem decode_split (α : Alphabet) (p : Bool) :
    ∀ (k : Nat) (s : List UInt8), s.length = 4 * k + 4 →
      Spec.Base64.decode α p s = (do
        let q ← quads α k s
        let r ← Spec.Base64.decode α p (s.drop (4 * k))
        pure (q ++ r))
  | 0, s, _ => by simp [quads]
  | k + 1, c0 :: c1 :: c2 :: c3 :: c4 :: rest, h => by
    have ih := decode_split α p k (c4 :: rest) (by simp only [List.length_cons] at h ⊢; omega_nc)
    rw [show 4 * (k + 1) = 4 * k + 4 from by omega_nc]
    simp only [Spec.Base64.decode, quads, ih, List.drop_succ_cons, Option.pure_def,
      Option.bind_eq_bind]
    cases decodeQuad α c0 c1 c2 c3 <;> cases quads α k (c4 :: rest) <;>
      cases Spec.Base64.decode α p ((c4 :: rest).drop (4 * k)) <;> simp
  | k + 1, [], h | k + 1, [_], h | k + 1, [_, _], h | k + 1, [_, _, _], h
  | k + 1, [_, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h <;> omega_nc

theorem mainLoop_length (isURL : Bool) :
    ∀ (k : Nat) (s : List UInt8) (acc : Nat) (o : List UInt8), 4 * k ≤ s.length →
      (mainLoop isURL k s acc o).2.1 = s.drop (4 * k) ∧
      (mainLoop isURL k s acc o).2.2.length = o.length + 3 * k
  | 0, s, acc, o, _ => by simp [mainLoop]
  | k + 1, c0 :: c1 :: c2 :: c3 :: f, acc, o, h => by
    obtain ⟨ih1, ih2⟩ := mainLoop_length isURL k f (acc ||| (tbl isURL c0 ||| tbl isURL c1 |||
      tbl isURL c2 ||| tbl isURL c3)) (o ++ pack (tbl isURL c0) (tbl isURL c1) (tbl isURL c2)
      (tbl isURL c3)) (by simp only [List.length_cons] at h; omega_nc)
    simp only [mainLoop]
    rw [ih1, ih2, show 4 * (k + 1) = 4 * k + 4 from by omega_nc]
    simp only [List.drop_succ_cons, List.length_append, pack, List.length_cons, List.length_nil,
      true_and]
    omega_nc
  | k + 1, [], _, _, h | k + 1, [_], _, _, h | k + 1, [_, _], _, _, h
  | k + 1, [_, _, _], _, _, h => by simp only [List.length_cons, List.length_nil] at h <;> omega_nc

/-- On valid characters the main loop is `quads`; any invalid character leaves the error
marker in the accumulator. -/
theorem mainLoop_std :
    ∀ (k : Nat) (s : List UInt8) (acc : Nat) (o : List UInt8), 4 * k ≤ s.length → Good acc →
      Good (mainLoop false k s acc o).1 ∧
      ((mainLoop false k s acc o).1 < 64 →
        acc < 64 ∧ ∃ q, quads std k s = some q ∧ (mainLoop false k s acc o).2.2 = o ++ q)
  | 0, s, acc, o, _, hacc => by simp [mainLoop, quads, hacc]
  | k + 1, c0 :: c1 :: c2 :: c3 :: f, acc, o, h, hacc => by
    have g0 := good_decodeRule c0; have g1 := good_decodeRule c1
    have g2 := good_decodeRule c2; have g3 := good_decodeRule c3
    have e01 := good_or g0 g1
    have e012 := good_or e01.1 g2
    have e0123 := good_or e012.1 g3
    have eacc := good_or hacc e0123.1
    have ih := mainLoop_std k f _ (o ++ pack (decodeRule c0) (decodeRule c1) (decodeRule c2)
      (decodeRule c3)) (by simp only [List.length_cons] at h; omega_nc) eacc.1
    simp only [mainLoop, tbl, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ih.1, fun hlt => ?_⟩
    obtain ⟨hlt', q, hq, ho⟩ := ih.2 hlt
    have ⟨ha, hv⟩ := eacc.2.mp hlt'
    have ⟨hv012, hd⟩ := e0123.2.mp hv
    have ⟨hv01, hc⟩ := e012.2.mp hv012
    have ⟨ha0, hb0⟩ := e01.2.mp hv01
    refine ⟨ha, pack (decodeRule c0) (decodeRule c1) (decodeRule c2) (decodeRule c3) ++ q,
      ?_, by rw [ho, List.append_assoc]⟩
    simp only [quads, decodeQuad, decodeRule_lt ha0, decodeRule_lt hb0, decodeRule_lt hc,
      decodeRule_lt hd, hq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      pack_eq ha0 hb0 hc hd]
  | k + 1, [], _, _, h, _ | k + 1, [_], _, _, h, _ | k + 1, [_, _], _, _, h, _
  | k + 1, [_, _, _], _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h <;> omega_nc

/-! ## The last group of `base64DecodeScalar` -/

theorem rule_cases (c : UInt8) :
    (∃ v, std.val c = some v ∧ decodeRule c = v ∧ v < 64) ∨
      (std.val c = none ∧ decodeRule c = kErr) := by
  rw [decodeRule_eq]
  cases h : std.val c with
  | none => exact Or.inr ⟨rfl, rfl⟩
  | some v => exact Or.inl ⟨v, rfl, rfl, (val_some h).1⟩

theorem err_or (x : Nat) (h : Good x) : kErr ||| x = kErr := by
  unfold Good kErr at *; apply ff_or; omega_nc

theorem or_err (x : Nat) (h : Good x) : x ||| kErr = kErr := by
  unfold Good kErr at *; apply or_ff; omega_nc

theorem good_lt {x : Nat} (h : x < 64) : Good x := Or.inl h

theorem good_err : Good kErr := Or.inr rfl

theorem lt_of_ne_err {x : Nat} (g : Good x) (h : x ≠ kErr) : x < 64 := by
  rcases g with g | g
  · exact g
  · exact absurd g h

theorem decodeTail_err (c0 c1 c2 c3 : UInt8) : (decodeTail c0 c1 c2 c3 kErr).1 = kErr := by
  have g01 := (good_or (good_decodeRule c0) (good_decodeRule c1)).1
  simp only [decodeTail]
  rw [err_or _ g01]
  split
  · split <;> rfl
  · rw [err_or _ (good_decodeRule c2)]
    split
    · split <;> rfl
    · exact err_or _ (good_decodeRule c3)

theorem or_kErr_of {x : Nat} (g : Good x) (h : ¬ x < 64) : x = kErr := by
  rcases g with g | g
  · exact absurd g h
  · exact g

theorem bne_kErr {x : Nat} (h : x < 64) : (x != kErr) = true := by
  unfold kErr; simp only [bne_iff_ne, ne_eq]; omega_nc

/-- Branch `xx==` of `base64DecodeTailScalar`. -/
theorem tail_two (c0 c1 : UInt8) (acc : Nat) (hacc : acc < 64) :
    ((decodeTail c0 c1 61 61 acc).1 != kErr) = (decodeFinal std [c0, c1]).isSome ∧
      (∀ t, decodeFinal std [c0, c1] = some t → (decodeTail c0 c1 61 61 acc).2 = t) := by
  have gacc : Good acc := Or.inl hacc
  simp only [decodeTail, and_self, ↓reduceIte, decodeFinal, Option.pure_def, Option.bind_eq_bind,
    and_15]
  rcases rule_cases c0 with ⟨a, h0, r0, ha⟩ | ⟨h0, r0⟩ <;>
    rcases rule_cases c1 with ⟨b, h1, r1, hb⟩ | ⟨h1, r1⟩ <;>
    simp only [h0, h1, r0, r1, Option.bind_some, Option.bind_none]
  · have hlt : acc ||| (a ||| b) < 64 :=
      (good_or gacc (good_or (good_lt ha) (good_lt hb)).1).2.mpr
        ⟨hacc, (good_or (good_lt ha) (good_lt hb)).2.mpr ⟨ha, hb⟩⟩
    by_cases hb16 : b % 16 = 0
    · simp only [hb16, ne_eq, not_true_eq_false, ↓reduceIte, Option.isSome_some,
        Option.some.injEq, bne_kErr hlt, true_and]
      intro t ht; subst ht
      rw [octet0 ha hb 0 0 (by omega_nc) (by omega_nc)]; simp [octets]
    · simp [hb16]
  · simp [or_err _ (good_lt ha), or_err _ gacc]
  · simp [err_or _ (good_lt hb), or_err _ gacc]
  · simp [err_or _ good_err, or_err _ gacc]

/-- Branch `xxx=` of `base64DecodeTailScalar`. -/
theorem tail_three (c0 c1 c2 : UInt8) (h2 : c2 ≠ 61) (acc : Nat) (hacc : acc < 64) :
    ((decodeTail c0 c1 c2 61 acc).1 != kErr) = (decodeFinal std [c0, c1, c2]).isSome ∧
      (∀ t, decodeFinal std [c0, c1, c2] = some t → (decodeTail c0 c1 c2 61 acc).2 = t) := by
  have gacc : Good acc := Or.inl hacc
  simp only [decodeTail, h2, false_and, ↓reduceIte, decodeFinal, Option.pure_def,
    Option.bind_eq_bind, and_3]
  have g01 := good_or (good_decodeRule c0) (good_decodeRule c1)
  have ga := good_or gacc g01.1
  have gc := good_or ga.1 (good_decodeRule c2)
  by_cases hall : decodeRule c0 < 64 ∧ decodeRule c1 < 64 ∧ decodeRule c2 < 64
  · obtain ⟨ha, hb, hc⟩ := hall
    rw [decodeRule_lt ha, decodeRule_lt hb, decodeRule_lt hc]
    simp only [Option.bind_some]
    have hlt := gc.2.mpr ⟨ga.2.mpr ⟨hacc, g01.2.mpr ⟨ha, hb⟩⟩, hc⟩
    by_cases hc4 : decodeRule c2 % 4 = 0
    · simp only [hc4, ne_eq, not_true_eq_false, ↓reduceIte, Option.isSome_some,
        Option.some.injEq, bne_kErr hlt, true_and]
      intro t ht; subst ht
      rw [octet0 ha hb _ 0 hc (by omega_nc), octet1 ha hb hc 0 (by omega_nc)]; simp [octets]
    · simp [hc4]
  · have herr : (acc ||| (decodeRule c0 ||| decodeRule c1) ||| decodeRule c2) = kErr :=
      or_kErr_of gc.1 (fun h => hall ⟨(g01.2.mp (ga.2.mp (gc.2.mp h).1).2).1,
        (g01.2.mp (ga.2.mp (gc.2.mp h).1).2).2, (gc.2.mp h).2⟩)
    rw [herr]
    have hnone : (std.val c0).bind (fun a => (std.val c1).bind (fun b => (std.val c2).bind
        (fun c => if c % 4 = 0 then some ((octets (join a b c 0)).take 2) else none))) = none := by
      rcases rule_cases c0 with ⟨a, h0, r0, ha⟩ | ⟨h0, r0⟩ <;>
        rcases rule_cases c1 with ⟨b, h1, r1, hb⟩ | ⟨h1, r1⟩ <;>
        rcases rule_cases c2 with ⟨c, h2', r2, hc⟩ | ⟨h2', r2⟩ <;>
        simp_all [kErr]
    rw [hnone]
    simp

/-- Branch with four characters of `base64DecodeTailScalar`. -/
theorem tail_four (c0 c1 c2 c3 : UInt8) (h3 : c3 ≠ 61) (acc : Nat) (hacc : acc < 64) :
    ((decodeTail c0 c1 c2 c3 acc).1 != kErr) = (decodeQuad std c0 c1 c2 c3).isSome ∧
      (∀ t, decodeQuad std c0 c1 c2 c3 = some t → (decodeTail c0 c1 c2 c3 acc).2 = t) := by
  have gacc : Good acc := Or.inl hacc
  simp only [decodeTail, h3, and_false, ↓reduceIte, decodeQuad, Option.pure_def,
    Option.bind_eq_bind]
  have g01 := good_or (good_decodeRule c0) (good_decodeRule c1)
  have ga := good_or gacc g01.1
  have gc := good_or ga.1 (good_decodeRule c2)
  have gd := good_or gc.1 (good_decodeRule c3)
  by_cases hall : decodeRule c0 < 64 ∧ decodeRule c1 < 64 ∧ decodeRule c2 < 64 ∧
      decodeRule c3 < 64
  · obtain ⟨ha, hb, hc, hd⟩ := hall
    rw [decodeRule_lt ha, decodeRule_lt hb, decodeRule_lt hc, decodeRule_lt hd]
    have hlt := gd.2.mpr ⟨gc.2.mpr ⟨ga.2.mpr ⟨hacc, g01.2.mpr ⟨ha, hb⟩⟩, hc⟩, hd⟩
    simp only [Option.bind_some, Option.isSome_some, bne_kErr hlt, Option.some.injEq, true_and]
    intro t ht; subst ht
    exact pack_eq ha hb hc hd
  · have herr : (acc ||| (decodeRule c0 ||| decodeRule c1) ||| decodeRule c2 ||| decodeRule c3)
        = kErr := by
      apply or_kErr_of gd.1
      intro h
      have := gd.2.mp h; have := gc.2.mp this.1; have := ga.2.mp this.1; have := g01.2.mp this.2
      apply hall; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all
    rw [herr]
    have hnone : (std.val c0).bind (fun a => (std.val c1).bind (fun b => (std.val c2).bind
        (fun c => (std.val c3).bind (fun d => some (octets (join a b c d)))))) = none := by
      rcases rule_cases c0 with ⟨a, h0, r0, ha⟩ | ⟨h0, r0⟩ <;>
        rcases rule_cases c1 with ⟨b, h1, r1, hb⟩ | ⟨h1, r1⟩ <;>
        rcases rule_cases c2 with ⟨c, h2, r2, hc⟩ | ⟨h2, r2⟩ <;>
        rcases rule_cases c3 with ⟨d, h3', r3, hd⟩ | ⟨h3', r3⟩ <;>
        simp_all [kErr]
    rw [hnone]
    simp

/-- The last group with a valid accumulator: success exactly when the strict decoder accepts
the group, with the same octets. -/
theorem decodeTail_spec (c0 c1 c2 c3 : UInt8) (acc : Nat) (hacc : acc < 64) :
    ((decodeTail c0 c1 c2 c3 acc).1 != kErr) =
        (Spec.Base64.decode std true [c0, c1, c2, c3]).isSome ∧
      (∀ t, Spec.Base64.decode std true [c0, c1, c2, c3] = some t →
        (decodeTail c0 c1 c2 c3 acc).2 = t) := by
  by_cases h3 : c3 = 61
  · subst h3
    by_cases h2 : c2 = 61
    · subst h2
      have hd : Spec.Base64.decode std true [c0, c1, 61, 61] = decodeFinal std [c0, c1] := by
        simp [Spec.Base64.decode, pad]
      rw [hd]; exact tail_two c0 c1 acc hacc
    · have hd : Spec.Base64.decode std true [c0, c1, c2, 61] = decodeFinal std [c0, c1, c2] := by
        simp [Spec.Base64.decode, pad, h2]
      rw [hd]; exact tail_three c0 c1 c2 h2 acc hacc
  · have hd : Spec.Base64.decode std true [c0, c1, c2, c3] = decodeQuad std c0 c1 c2 c3 := by
      simp [Spec.Base64.decode, pad, h3]
    rw [hd]; exact tail_four c0 c1 c2 c3 h3 acc hacc

theorem quads_lt :
    ∀ (k : Nat) (s : List UInt8) (acc : Nat) (o : List UInt8) (q : List UInt8),
      quads std k s = some q → acc < 64 → (mainLoop false k s acc o).1 < 64
  | 0, s, acc, o, q, _, hacc => by simp [mainLoop, hacc]
  | k + 1, c0 :: c1 :: c2 :: c3 :: f, acc, o, q, h, hacc => by
    simp only [quads, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨qq, hqq, r, hr, _⟩ := h
    simp only [decodeQuad, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hqq
    obtain ⟨a, h0, b, h1, c, h2, d, h3, _⟩ := hqq
    have ra : decodeRule c0 < 64 := by rw [decodeRule_eq, h0]; exact (val_some h0).1
    have rb : decodeRule c1 < 64 := by rw [decodeRule_eq, h1]; exact (val_some h1).1
    have rc : decodeRule c2 < 64 := by rw [decodeRule_eq, h2]; exact (val_some h2).1
    have rd : decodeRule c3 < 64 := by rw [decodeRule_eq, h3]; exact (val_some h3).1
    simp only [mainLoop, tbl, Bool.false_eq_true, ↓reduceIte]
    apply quads_lt k f _ _ r hr
    exact Nat.or_lt_two_pow (n := 6) hacc (Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) ra rb) rc) rd)
  | k + 1, [], _, _, _, h, _ | k + 1, [_], _, _, _, h, _ | k + 1, [_, _], _, _, _, h, _
  | k + 1, [_, _, _], _, _, _, h, _ => by simp [quads] at h

theorem length_encode_padded (α : Alphabet) : ∀ bs, (Spec.Base64.encode α true bs).length % 4 = 0
  | [] => rfl
  | [_] => by simp [Spec.Base64.encode, quad]
  | [_, _] => by simp [Spec.Base64.encode, quad]
  | _ :: _ :: _ :: rest => by
    have := length_encode_padded α rest
    simp only [Spec.Base64.encode, quad, List.length_append, List.length_cons, List.length_nil]; omega_nc

theorem four_of_length {s : List UInt8} (h : s.length = 4) : ∃ c0 c1 c2 c3, s = [c0, c1, c2, c3] := by
  match s, h with
  | [c0, c1, c2, c3], _ => exact ⟨c0, c1, c2, c3, rfl⟩

/-- `base64DecodeScalar` succeeds exactly on the strings that RFC 4648 §4 strict decoding
(padding required, alphabet only, zero pad bits) accepts. -/
theorem decode_success (s : List UInt8) :
    (Model.Base64.decode s).1 = (Spec.Base64.decode std true s).isSome ∧
      ∀ bs, Spec.Base64.decode std true s = some bs → (Model.Base64.decode s).2 = bs := by
  by_cases h0 : s.length = 0
  · rw [List.length_eq_zero_iff] at h0; subst h0; simp [Model.Base64.decode, Spec.Base64.decode]
  by_cases h4 : s.length % 4 ≠ 0
  · have hnone : Spec.Base64.decode std true s = none := by
      cases hd : Spec.Base64.decode std true s with
      | none => rfl
      | some bs =>
        have := length_encode_padded std bs
        rw [encode_decode true s bs hd] at this; exact absurd this h4
    simp [Model.Base64.decode, h0, h4, hnone]
  · obtain ⟨k, hkdef⟩ : ∃ k, s.length / 4 - 1 = k := ⟨_, rfl⟩
    have hk : s.length = 4 * k + 4 := by omega_nc
    have hl := mainLoop_length false k s 0 [] (by omega_nc)
    obtain ⟨c0, c1, c2, c3, hrest⟩ := four_of_length (s := s.drop (4 * k)) (by simp; omega_nc)
    have hml : mainLoop false k s 0 [] =
        ((mainLoop false k s 0 []).1, [c0, c1, c2, c3], (mainLoop false k s 0 []).2.2) := by
      rw [← hrest, ← hl.1]
    have hsplit := decode_split std true k s hk
    rw [hrest] at hsplit
    have hm := mainLoop_std k s 0 [] (by omega_nc) (Or.inl (by decide))
    simp only [ne_eq, Decidable.not_not] at h4
    simp only [Model.Base64.decode, h0, h4, ↓reduceIte, hkdef, ne_eq, not_true_eq_false]
    rw [hml]
    simp only
    rcases hm.1 with hlt | herr
    · obtain ⟨_, q, hq, ho⟩ := hm.2 hlt
      have ts := decodeTail_spec c0 c1 c2 c3 _ hlt
      rw [hsplit, hq]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      cases hd : Spec.Base64.decode std true [c0, c1, c2, c3] with
      | none => simp only [hd] at ts; simp [ts.1]
      | some t =>
        simp only [hd] at ts
        simp only [ts.1, Option.bind_some, Option.isSome_some, Option.some.injEq, true_and]
        intro bs hbs; subst hbs
        rw [ho, ts.2 t rfl]; rfl
    · rw [herr, decodeTail_err]
      have hq : quads std k s = none := by
        cases hq : quads std k s with
        | none => rfl
        | some q => have := quads_lt k s 0 [] q hq (by decide); rw [herr] at this
                    simp [kErr] at this
      rw [hsplit, hq]
      simp

/-! ## base64URLDecodeScalar on strict encodings -/

theorem encode_append (α : Alphabet) (p : Bool) :
    ∀ (xs ys : List UInt8), xs.length % 3 = 0 →
      Spec.Base64.encode α p (xs ++ ys) = Spec.Base64.encode α p xs ++ Spec.Base64.encode α p ys
  | [], ys, _ => by simp [Spec.Base64.encode]
  | a :: b :: c :: xs, ys, h => by
    have := encode_append α p xs ys (by simp only [List.length_cons] at h; omega_nc)
    simp only [List.cons_append, Spec.Base64.encode, this, List.append_assoc]
  | [_], _, h | [_, _], _, h => by simp at h

theorem length_encode_full (α : Alphabet) (p : Bool) :
    ∀ (xs : List UInt8), xs.length % 3 = 0 → (Spec.Base64.encode α p xs).length = xs.length / 3 * 4
  | [] => by simp [Spec.Base64.encode]
  | a :: b :: c :: xs => by
    intro h
    have := length_encode_full α p xs (by simp only [List.length_cons] at h; omega_nc)
    simp only [Spec.Base64.encode, quad, List.length_append, List.length_cons, List.length_nil, this]
    simp only [List.length_cons] at h ⊢; omega_nc
  | [_] | [_, _] => by intro h; simp at h

theorem mainLoop_enc (isURL : Bool) (α : Alphabet) (p : Bool)
    (htbl : ∀ v, v < 64 → tbl isURL (α.sym v) = v) :
    ∀ (k : Nat) (xs rest : List UInt8) (acc : Nat) (o : List UInt8), xs.length = 3 * k →
      (mainLoop isURL k (Spec.Base64.encode α p xs ++ rest) acc o).2 = (rest, o ++ xs) ∧
      (acc < 64 → (mainLoop isURL k (Spec.Base64.encode α p xs ++ rest) acc o).1 < 64)
  | 0, [], rest, acc, o, _ => by simp [Spec.Base64.encode, mainLoop]
  | k + 1, a :: b :: c :: xs, rest, acc, o, h => by
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
    have m6 : ∀ x : Nat, x % 64 < 64 := fun x => Nat.mod_lt _ (by decide)
    have hlen : xs.length = 3 * k := by simp at h; omega_nc
    simp only [Spec.Base64.encode, quad, List.cons_append, mainLoop,
      htbl _ (m6 _), List.nil_append]
    rw [pack_eq (m6 _) (m6 _) (m6 _) (m6 _), octets_join]
    refine ⟨?_, fun hacc => ?_⟩
    · rw [(mainLoop_enc isURL α p htbl k xs rest _ _ hlen).1]; simp
    · exact (mainLoop_enc isURL α p htbl k xs rest _ _ hlen).2
        (Nat.or_lt_two_pow (n := 6) hacc (Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) (m6 _) (m6 _)) (m6 _)) (m6 _)))
  | 0, _ :: _, _, _, _, h => by simp at h
  | k + 1, [], _, _, _, h | k + 1, [_], _, _, _, h | k + 1, [_, _], _, _, _, h => by
    simp at h <;> omega_nc

theorem strip_two (s0 s1 : UInt8) (_h1 : s1 ≠ 61) (p : Bool) :
    stripValidPadding ([s0, s1] ++ (if p then [pad, pad] else [])) = [s0, s1] := by
  cases p <;> simp [stripValidPadding, pad]

theorem strip_three (s0 s1 s2 : UInt8) (h2 : s2 ≠ 61) (p : Bool) :
    stripValidPadding ([s0, s1, s2] ++ (if p then [pad] else [])) = [s0, s1, s2] := by
  cases p <;> simp [stripValidPadding, pad, h2]

theorem strip_four (s0 s1 s2 s3 : UInt8) (h3 : s3 ≠ 61) :
    stripValidPadding [s0, s1, s2, s3] = [s0, s1, s2, s3] := by
  simp [stripValidPadding, h3]

theorem urlLast_enc (α : Alphabet) (hα : α.Valid) (p : Bool)
    (htbl : ∀ v, v < 64 → urlDecodeRule (α.sym v) = v) (acc : Nat) (hacc : acc < 64) :
    ∀ (ys : List UInt8), 1 ≤ ys.length → ys.length ≤ 3 →
      (urlLast (Spec.Base64.encode α p ys) acc).1 < 64 ∧
        (urlLast (Spec.Base64.encode α p ys) acc).2 = ys
  | [a], _, _ => by
    have ha := a.toNat_lt
    have m6 : ∀ x : Nat, x % 64 < 64 := fun x => Nat.mod_lt _ (by decide)
    have hne := sym_ne_pad hα (m6 ((a.toNat * 65536) / 4096))
    simp only [Spec.Base64.encode, quad, List.take_succ_cons, List.take_zero, urlLast]
    rw [strip_two _ _ hne p]
    simp only [htbl _ (m6 _)]
    refine ⟨Nat.or_lt_two_pow (n := 6) hacc (Nat.or_lt_two_pow (n := 6) (m6 _) (m6 _)), ?_⟩
    simp only [List.cons.injEq, and_true, Nat.shiftRight_eq_div_pow]
    rw [shl_or _ _ _ (by omega_nc)]
    apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega_nc
  | [a, b], _, _ => by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    have m6 : ∀ x : Nat, x % 64 < 64 := fun x => Nat.mod_lt _ (by decide)
    have hne := sym_ne_pad hα (m6 ((a.toNat * 65536 + b.toNat * 256) / 64))
    simp only [Spec.Base64.encode, quad, List.take_succ_cons, List.take_zero, urlLast]
    rw [strip_three _ _ _ hne p]
    simp only [htbl _ (m6 _)]
    refine ⟨Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) hacc (Nat.or_lt_two_pow (n := 6) (m6 _) (m6 _))) (m6 _), ?_⟩
    simp only [List.cons.injEq, and_true, Nat.shiftRight_eq_div_pow]
    rw [shl_or _ _ _ (by omega_nc), shl_or _ _ _ (by omega_nc)]
    constructor <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;> omega_nc
  | [a, b, c], _, _ => by
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
    have m6 : ∀ x : Nat, x % 64 < 64 := fun x => Nat.mod_lt _ (by decide)
    have hne := sym_ne_pad hα (m6 (a.toNat * 65536 + b.toNat * 256 + c.toNat))
    simp only [Spec.Base64.encode, quad, List.append_nil, urlLast]
    rw [strip_four _ _ _ _ hne]
    simp only [htbl _ (m6 _)]
    refine ⟨Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) hacc (Nat.or_lt_two_pow (n := 6) (m6 _) (m6 _))) (m6 _))
      (m6 _), ?_⟩
    have := pack_eq (m6 ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 262144))
      (m6 ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 4096))
      (m6 ((a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64))
      (m6 (a.toNat * 65536 + b.toNat * 256 + c.toNat))
    rw [octets_join] at this
    simp only [pack] at this
    exact this
  | [], h, _ => by simp at h
  | _ :: _ :: _ :: _ :: _, _, h => by simp at h

/-- `base64URLDecodeScalar` accepts every strict encoding in an alphabet whose characters its
table maps back (both RFC 4648 alphabets), padded or not, with the encoded octets. -/
theorem urlDecode_encode (α : Alphabet) (hα : α.Valid) (p : Bool)
    (htbl : ∀ v, v < 64 → urlDecodeRule (α.sym v) = v) (bs : List UInt8) :
    urlDecode (Spec.Base64.encode α p bs) = (true, bs) := by
  by_cases hb0 : bs = []
  · subst hb0; simp [urlDecode, Spec.Base64.encode]
  obtain ⟨k, hk⟩ : ∃ k, k = (bs.length - 1) / 3 := ⟨_, rfl⟩
  have hbl : bs.length ≠ 0 := by simpa using hb0
  have hsplit : bs = bs.take (3 * k) ++ bs.drop (3 * k) := (List.take_append_drop _ _).symm
  have hfl : (bs.take (3 * k)).length = 3 * k := by simp; omega_nc
  have hll1 : 1 ≤ (bs.drop (3 * k)).length := by simp; omega_nc
  have hll3 : (bs.drop (3 * k)).length ≤ 3 := by simp; omega_nc
  have henc := encode_append α p (bs.take (3 * k)) (bs.drop (3 * k)) (by rw [hfl]; omega_nc)
  rw [← hsplit] at henc
  have htbl' : ∀ v, v < 64 → tbl true (α.sym v) = v := by
    intro v hv; simp only [tbl, ↓reduceIte]; exact htbl v hv
  have hml0 := mainLoop_enc true α p htbl' k (bs.take (3 * k))
    (Spec.Base64.encode α p (bs.drop (3 * k))) 0 [] hfl
  obtain ⟨acc, hacc, hml⟩ : ∃ acc, acc < 64 ∧ mainLoop true k (Spec.Base64.encode α p
      (bs.take (3 * k)) ++ Spec.Base64.encode α p (bs.drop (3 * k))) 0 [] =
      (acc, Spec.Base64.encode α p (bs.drop (3 * k)), bs.take (3 * k)) :=
    ⟨_, hml0.2 (by decide), Prod.ext rfl (by rw [hml0.1, List.nil_append])⟩
  have hlast0 := urlLast_enc α hα p htbl acc hacc (bs.drop (3 * k)) hll1 hll3
  obtain ⟨acc', hacc', hlast⟩ : ∃ acc', acc' < 64 ∧
      urlLast (Spec.Base64.encode α p (bs.drop (3 * k))) acc = (acc', bs.drop (3 * k)) :=
    ⟨_, hlast0.1, Prod.ext rfl hlast0.2⟩
  have hlen_full := length_encode_full α p (bs.take (3 * k)) (by rw [hfl]; omega_nc)
  rw [hfl] at hlen_full
  have hlen_last : 2 ≤ (Spec.Base64.encode α p (bs.drop (3 * k))).length ∧
      (Spec.Base64.encode α p (bs.drop (3 * k))).length ≤ 4 ∧
      ((Spec.Base64.encode α p (bs.drop (3 * k))).length = 4 ∨
        (Spec.Base64.encode α p (bs.drop (3 * k))).length % 4 ≠ 0) := by
    generalize bs.drop (3 * k) = ys at hll1 hll3
    match ys, hll1, hll3 with
    | [_], _, _ => cases p <;> simp [Spec.Base64.encode, quad]
    | [_, _], _, _ => cases p <;> simp [Spec.Base64.encode, quad]
    | [_, _, _], _, _ => simp [Spec.Base64.encode, quad]
  have hsteps : (Spec.Base64.encode α p bs).length / 4 -
      (if (Spec.Base64.encode α p bs).length % 4 = 0 then 1 else 0) = k := by
    rw [henc, List.length_append, hlen_full]
    split <;> omega_nc
  have hne : (Spec.Base64.encode α p bs).length ≠ 0 := by
    rw [henc, List.length_append]; omega_nc
  unfold urlDecode
  simp only [hne, ↓reduceIte, hsteps]
  rw [henc, hml]
  rw [ite_eq_right (show ¬ (Spec.Base64.encode α p (bs.drop (3 * k))).length < 2 by omega_nc), hlast]
  simp only [bne_kErr hacc', ← hsplit]

theorem urlDecodeRule_sym_url : ∀ v, v < 64 → urlDecodeRule (url.sym v) = v := by decide +kernel
theorem urlDecodeRule_sym_std : ∀ v, v < 64 → urlDecodeRule (std.sym v) = v := by decide +kernel

/-- Every strict base64url or base64 encoding, padded or not, is accepted by
`base64URLDecodeScalar` with the same octets. -/
theorem urlDecode_complete (α : Alphabet) (hα : α = url ∨ α = std) (p : Bool)
    (s bs : List UInt8) (h : Spec.Base64.decode α p s = some bs) : urlDecode s = (true, bs) := by
  rw [← encode_decode p s bs h]
  rcases hα with rfl | rfl
  · exact urlDecode_encode url url_valid p urlDecodeRule_sym_url bs
  · exact urlDecode_encode std std_valid p urlDecodeRule_sym_std bs

/-! ## Octets written against the allocated buffer -/

theorem last_two {pre : List UInt8} {c0 c1 c2 c3 : UInt8} :
    paddingToSubtract (pre ++ [c0, c1, c2, c3]) = paddingToSubtract [c0, c1, c2, c3] := by
  have h1 : (pre ++ [c0, c1, c2, c3]).getLast? = some c3 := by simp
  have h2 : (pre ++ [c0, c1, c2, c3]).dropLast = pre ++ [c0, c1, c2] := by
    rw [List.dropLast_append_of_ne_nil (by simp)]; rfl
  simp only [paddingToSubtract, h1, h2]
  simp

theorem decodeTail_length (c0 c1 c2 c3 : UInt8) (acc : Nat) :
    (decodeTail c0 c1 c2 c3 acc).2.length = 3 - paddingToSubtract [c0, c1, c2, c3] := by
  simp only [decodeTail, paddingToSubtract]
  by_cases h3 : c3 = 61 <;> by_cases h2 : c2 = 61 <;> simp [h2, h3]

theorem padding_le (g : List UInt8) : paddingToSubtract g ≤ 2 := by
  simp only [paddingToSubtract]; split <;> split <;> omega_nc

/-- `base64DecodeScalar` writes at most the `base64DecodedSize` octets that
`base64Decode(std::string_view)` allocates. -/
theorem decode_written (s : List UInt8) :
    (Model.Base64.decode s).2.length ≤ decodedSize s := by
  by_cases h0 : s.length = 0
  · simp [Model.Base64.decode, h0]
  by_cases h4 : s.length % 4 ≠ 0
  · simp [Model.Base64.decode, h0, h4]
  obtain ⟨k, hkdef⟩ : ∃ k, s.length / 4 - 1 = k := ⟨_, rfl⟩
  have hk : s.length = 4 * k + 4 := by omega_nc
  have hl := mainLoop_length false k s 0 [] (by omega_nc)
  obtain ⟨c0, c1, c2, c3, hrest⟩ := four_of_length (s := s.drop (4 * k)) (by simp; omega_nc)
  have hml : mainLoop false k s 0 [] =
      ((mainLoop false k s 0 []).1, [c0, c1, c2, c3], (mainLoop false k s 0 []).2.2) := by
    rw [← hrest, ← hl.1]
  have hs : s = s.take (4 * k) ++ [c0, c1, c2, c3] := by
    rw [← hrest, List.take_append_drop]
  simp only [ne_eq, Decidable.not_not] at h4
  simp only [Model.Base64.decode, h0, h4, ↓reduceIte, hkdef, ne_eq, not_true_eq_false]
  rw [hml]
  simp only [List.length_append, decodeTail_length, hl.2, decodedSize, List.length_nil]
  rw [hs, last_two, ← hs]
  have := padding_le [c0, c1, c2, c3]
  rw [ite_eq_right (by omega_nc)]
  omega_nc

theorem strip_length (g : List UInt8) (h : g.length = 4) :
    (stripValidPadding g).length = 4 - paddingToSubtract g := by
  obtain ⟨c0, c1, c2, c3, rfl⟩ := four_of_length h
  simp only [stripValidPadding, paddingToSubtract]
  by_cases h3 : c3 = 61 <;> by_cases h2 : c2 = 61 <;> simp [h2, h3]

theorem urlLast_length (g : List UInt8) (acc : Nat) (h2 : 2 ≤ (stripValidPadding g).length)
    (h4 : (stripValidPadding g).length ≤ 4) :
    (urlLast g acc).2.length = (stripValidPadding g).length - 1 := by
  unfold urlLast
  generalize stripValidPadding g = t at h2 h4
  match t, h2, h4 with
  | [_, _], _, _ => rfl
  | [_, _, _], _, _ => rfl
  | [_, _, _, _], _, _ => rfl

theorem strip_short (g : List UInt8) (h : g.length ≠ 4) : stripValidPadding g = g := by
  simp [stripValidPadding, h]

/-- `base64URLDecodeScalar` writes at most the `base64URLDecodedSize` octets that
`base64URLDecode(std::string_view)` allocates. -/
theorem urlDecode_written (s : List UInt8) :
    (urlDecode s).2.length ≤ urlDecodedSize s := by
  by_cases h0 : s.length = 0
  · simp [urlDecode, h0]
  obtain ⟨k, hkdef⟩ : ∃ k, s.length / 4 - (if s.length % 4 = 0 then 1 else 0) = k := ⟨_, rfl⟩
  have hkle : 4 * k ≤ s.length := by split at hkdef <;> omega_nc
  have hl := mainLoop_length true k s 0 [] hkle
  have hml : mainLoop true k s 0 [] = ((mainLoop true k s 0 []).1, s.drop (4 * k),
      (mainLoop true k s 0 []).2.2) := by rw [← hl.1]
  have hfl : (s.drop (4 * k)).length = (if s.length % 4 = 0 then 4 else s.length % 4) := by
    simp only [List.length_drop]; split at hkdef <;> split <;> omega_nc
  have hk3 : 3 * k = s.length / 4 * 3 - (if s.length % 4 = 0 then 3 else 0) := by
    split at hkdef <;> split <;> omega_nc
  simp only [urlDecode, h0, ↓reduceIte, hkdef]
  rw [hml]
  simp only
  by_cases hlt : (s.drop (4 * k)).length < 2
  · rw [ite_eq_left hlt]
    have hm1 : s.length % 4 = 1 := by rw [hfl] at hlt; split at hlt <;> omega_nc
    simp only [hl.2, List.length_nil, Nat.zero_add, urlDecodedSize, hm1]
    split <;> simp <;> omega_nc
  · rw [ite_eq_right hlt]
    simp only [List.length_append, hl.2, List.length_nil, Nat.zero_add]
    by_cases hm : s.length % 4 = 0
    · have hf4 : (s.drop (4 * k)).length = 4 := by rw [hfl]; simp [hm]
      have hst := strip_length _ hf4
      have hpad := padding_le (s.drop (4 * k))
      rw [urlLast_length _ _ (by omega_nc) (by omega_nc), hst]
      obtain ⟨c0, c1, c2, c3, hc⟩ := four_of_length hf4
      have hs : s = s.take (4 * k) ++ [c0, c1, c2, c3] := by
        rw [← hc, List.take_append_drop]
      have hp : paddingToSubtract s = paddingToSubtract (s.drop (4 * k)) := by
        rw [hc, hs, last_two]
      simp only [urlDecodedSize, hm, ↓reduceIte, hp, gt_iff_lt, Nat.lt_irrefl]
      rw [ite_eq_right (show ¬ s.length < 2 by omega_nc)]
      simp only [hm, ↓reduceIte] at hk3
      omega_nc
    · simp only [hm, ↓reduceIte] at hfl
      have hfl' : (s.drop (4 * k)).length ≠ 4 := by omega_nc
      rw [urlLast_length _ _ (by rw [strip_short _ hfl']; omega_nc)
        (by rw [strip_short _ hfl', hfl]; omega_nc), strip_short _ hfl', hfl]
      simp only [urlDecodedSize, hm, ↓reduceIte]
      simp only [hm, ↓reduceIte] at hk3
      rw [ite_eq_right (show ¬ s.length < 2 by omega_nc), ite_eq_left (show s.length % 4 > 0 by omega_nc)]
      omega_nc

end FollyCodec.Relation.Base64
