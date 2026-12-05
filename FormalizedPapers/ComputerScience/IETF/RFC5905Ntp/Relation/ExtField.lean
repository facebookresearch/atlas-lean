/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.ExtField

open scoped Quic

/-!
# Relation: extension-field framing (RFC 7822) vs `extension_fields.go`

The model's parser reads exactly the TLV framings `frames efs` whose fields have a body
length divisible by 4 and a Length that fits 16 bits, and re-encoding what it parsed
reproduces the input octet for octet. That second fact is what makes
`AssociatedData` (RFC 8915 §5.6) cover the bytes the peer sent
(`Relation.associatedData_prefix`). The receiver accepts any Length that is a multiple of
4 from 4 up (`parse_ok_iff`), including the 4-, 8- and 12-octet fields RFC 7822 §3 (RFC 5905 §7.5 as updated) puts
below the 16-octet minimum (`parse_short_field` is the 4-octet witness).
-/

namespace Ntp.Relation

open Ntp Ntp.Spec Ntp.Go

/-- A field the parser can produce and the encoder writes back unchanged. -/
def Canonical (e : ExtField) : Prop :=
  e.type < 65536 ∧ e.body.length % 4 = 0 ∧ e.body.length + 4 < 65536

theorem padTo_four (n : Nat) : padTo n 4 = pad4 n := by
  unfold padTo pad4
  rw [show n + 4 - 1 = n + 3 by omega, show (4 : Nat) - 1 = 3 by rfl, and_three]
  omega

theorem encodedSize_eq (ef : ExtField) : encodedSize ef = max (pad4 (4 + ef.body.length)) 4 := by
  simp [encodedSize, extensionHeaderSize, extensionAlignment, extensionMinSize, padTo_four]

theorem encodedSize_canonical {ef : ExtField} (h : ef.body.length % 4 = 0) :
    encodedSize ef = ef.body.length + 4 := by
  rw [encodedSize_eq, pad4_eq_self (by omega)]; omega

/-- A canonical field is written as its RFC 7822 frame. -/
theorem writeEF_canonical {ef : ExtField} (h : ef.body.length % 4 = 0) :
    writeEF ef = ef.frame := by
  simp [writeEF, ExtField.frame, encodedSize_canonical h, extensionHeaderSize, zeros]

theorem writeExtensionFields_canonical {efs : List ExtField} (h : ∀ e ∈ efs, Canonical e) :
    writeExtensionFields efs = frames efs := by
  induction efs with
  | nil => rfl
  | cons e es ih =>
    simp only [writeExtensionFields, frames, List.map_cons, List.flatten_cons] at ih ⊢
    rw [writeEF_canonical (h e (by simp)).2.1, ih (fun x hx => h x (by simp [hx]))]

theorem writeExtensionFields_append (a b : List ExtField) :
    writeExtensionFields (a ++ b) = writeExtensionFields a ++ writeExtensionFields b := by
  simp [writeExtensionFields]

theorem beBytes_two (a b : UInt8) : beBytes 2 (beNat [a, b]) = [a, b] := by
  have := beBytes_beNat [a, b]; simpa using this

theorem beNat_two_lt (a b : UInt8) : beNat [a, b] < 65536 := by
  have := beNat_lt [a, b]; simpa using this

/-- One parse step: the frame the loop cuts off is written back unchanged. -/
theorem writeEF_take (a0 a1 a2 a3 : UInt8) (rest : List UInt8)
    (h4 : 4 ≤ beNat [a2, a3]) (hm : beNat [a2, a3] % 4 = 0)
    (hle : beNat [a2, a3] ≤ rest.length + 4) :
    writeEF ⟨beNat [a0, a1], rest.take (beNat [a2, a3] - 4)⟩ =
      [a0, a1, a2, a3] ++ rest.take (beNat [a2, a3] - 4) := by
  have hlen : (rest.take (beNat [a2, a3] - 4)).length = beNat [a2, a3] - 4 := by
    simp; omega_nc
  rw [writeEF_canonical (by rw [hlen]; omega)]
  simp only [ExtField.frame, hlen, beBytes_two]
  rw [show beNat [a2, a3] - 4 + 4 = beNat [a2, a3] by omega, beBytes_two]
  rfl

theorem parseLoop_bad (fuel : Nat) (a0 a1 a2 a3 : UInt8) (rest : List UInt8)
    (acc : List ExtField) (off : Nat) (h : beNat [a2, a3] < 4 ∨ beNat [a2, a3] % 4 ≠ 0) :
    parseLoop (fuel + 1) (a0 :: a1 :: a2 :: a3 :: rest) acc off =
      (acc, off, some .lengthInvalid) := by
  have hc : (decide (beNat [a2, a3] < 4) || beNat [a2, a3] % 4 != 0) = true := by
    rcases h with h | h <;> simp [h]
  have hlen : ¬ (rest.length + 1 + 1 + 1 + 1 < 4) := by omega
  simp only [parseLoop, List.length_cons, extensionHeaderSize, extensionMinSize,
    extensionAlignment, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  simp [hlen, hc]

theorem parseLoop_short (fuel : Nat) (a0 a1 a2 a3 : UInt8) (rest : List UInt8)
    (acc : List ExtField) (off : Nat) (h4 : 4 ≤ beNat [a2, a3]) (hm : beNat [a2, a3] % 4 = 0)
    (hs : rest.length + 4 < beNat [a2, a3]) :
    parseLoop (fuel + 1) (a0 :: a1 :: a2 :: a3 :: rest) acc off =
      (acc, off, some .truncated) := by
  have hc : (decide (beNat [a2, a3] < 4) || beNat [a2, a3] % 4 != 0) = false := by
    simp; omega_nc
  have hlen : ¬ (rest.length + 1 + 1 + 1 + 1 < 4) := by omega
  have hs' : rest.length + 1 + 1 + 1 + 1 < beNat [a2, a3] := by omega
  simp only [parseLoop, List.length_cons, extensionHeaderSize, extensionMinSize,
    extensionAlignment, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  simp [hlen, hc, hs']

theorem parseLoop_step (fuel : Nat) (a0 a1 a2 a3 : UInt8) (rest : List UInt8)
    (acc : List ExtField) (off : Nat) (h4 : 4 ≤ beNat [a2, a3]) (hm : beNat [a2, a3] % 4 = 0)
    (hle : beNat [a2, a3] ≤ rest.length + 4) :
    parseLoop (fuel + 1) (a0 :: a1 :: a2 :: a3 :: rest) acc off =
      parseLoop fuel (rest.drop (beNat [a2, a3] - 4))
        (acc ++ [⟨beNat [a0, a1], rest.take (beNat [a2, a3] - 4)⟩]) (off + beNat [a2, a3]) := by
  have hc : (decide (beNat [a2, a3] < 4) || beNat [a2, a3] % 4 != 0) = false := by
    simp; omega_nc
  have hlen : ¬ (rest.length + 1 + 1 + 1 + 1 < 4) := by omega
  have hs' : ¬ (rest.length + 1 + 1 + 1 + 1 < beNat [a2, a3]) := by omega
  have hd : (a0 :: a1 :: a2 :: a3 :: rest).drop (beNat [a2, a3]) =
      rest.drop (beNat [a2, a3] - 4) := by
    conv => lhs; rw [show beNat [a2, a3] = beNat [a2, a3] - 4 + 4 by omega]
    rfl
  have ht : ((a0 :: a1 :: a2 :: a3 :: rest).take (beNat [a2, a3])).drop 4 =
      rest.take (beNat [a2, a3] - 4) := by
    conv => lhs; rw [show beNat [a2, a3] = beNat [a2, a3] - 4 + 4 by omega]
    rfl
  simp only [parseLoop, List.length_cons, extensionHeaderSize, extensionMinSize,
    extensionAlignment]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hd ht ⊢
  simp [hlen, hc, hs']
  rw [hd, ht]

/-- The loop's fields re-encode to the octets it consumed, which open `b`; on success
they are all of `b`. Every field it produces is canonical. -/
theorem parseLoop_frames (fuel : Nat) (b : List UInt8) (acc : List ExtField) (off : Nat)
    (hf : b.length ≤ fuel) :
    ∃ fs r, (parseLoop fuel b acc off).1 = acc ++ fs ∧
      (parseLoop fuel b acc off).2.1 = off + (writeExtensionFields fs).length ∧
      b = writeExtensionFields fs ++ r ∧
      ((parseLoop fuel b acc off).2.2 = none → r = []) ∧
      (∀ e ∈ fs, Canonical e) := by
  induction fuel generalizing b acc off with
  | zero =>
    match b, hf with
    | [], _ => exact ⟨[], [], by simp [parseLoop, writeExtensionFields]⟩
  | succ fuel ih =>
    match b with
    | [] => exact ⟨[], [], by simp [parseLoop, writeExtensionFields]⟩
    | [x] => exact ⟨[], [x], by simp [parseLoop, extensionHeaderSize, writeExtensionFields]⟩
    | [x, y] =>
      exact ⟨[], [x, y], by simp [parseLoop, extensionHeaderSize, writeExtensionFields]⟩
    | [x, y, z] =>
      exact ⟨[], [x, y, z], by simp [parseLoop, extensionHeaderSize, writeExtensionFields]⟩
    | a0 :: a1 :: a2 :: a3 :: rest =>
      by_cases hbad : beNat [a2, a3] < 4 ∨ beNat [a2, a3] % 4 ≠ 0
      · refine ⟨[], a0 :: a1 :: a2 :: a3 :: rest, ?_⟩
        rw [parseLoop_bad fuel a0 a1 a2 a3 rest acc off hbad]
        simp [writeExtensionFields]
      · have hbad' := not_or.mp hbad
        have h4 : 4 ≤ beNat [a2, a3] := Nat.not_lt.mp hbad'.1
        have hm : beNat [a2, a3] % 4 = 0 := Decidable.of_not_not hbad'.2
        clear hbad hbad'
        by_cases hshort : rest.length + 4 < beNat [a2, a3]
        · refine ⟨[], a0 :: a1 :: a2 :: a3 :: rest, ?_⟩
          rw [parseLoop_short fuel a0 a1 a2 a3 rest acc off h4 hm hshort]
          simp [writeExtensionFields]
        · have hle : beNat [a2, a3] ≤ rest.length + 4 := by omega
          rw [parseLoop_step fuel a0 a1 a2 a3 rest acc off h4 hm hle]
          obtain ⟨fs, r, h1, h2, h3, h4', h5⟩ := ih (rest.drop (beNat [a2, a3] - 4))
            (acc ++ [⟨beNat [a0, a1], rest.take (beNat [a2, a3] - 4)⟩])
            (off + beNat [a2, a3]) (by simp at hf ⊢; omega)
          have hw := writeEF_take a0 a1 a2 a3 rest h4 hm hle
          have hwl : (writeEF ⟨beNat [a0, a1], rest.take (beNat [a2, a3] - 4)⟩).length =
              beNat [a2, a3] := by rw [hw]; simp; omega
          refine ⟨⟨beNat [a0, a1], rest.take (beNat [a2, a3] - 4)⟩ :: fs, r, ?_, ?_, ?_, h4', ?_⟩
          · rw [h1]; simp
          · rw [h2]
            simp only [writeExtensionFields, List.map_cons, List.flatten_cons,
              List.length_append] at hwl ⊢
            rw [hwl]; omega
          · simp only [writeExtensionFields, List.map_cons, List.flatten_cons] at h3 ⊢
            rw [hw, List.append_assoc, List.append_assoc, ← h3]
            simp only [List.cons_append, List.nil_append]
            rw [List.take_append_drop]
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · have := beNat_two_lt a2 a3
              have := beNat_two_lt a0 a1
              refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
            · exact h5 e he

/-- `ParseExtensionFields` success: the fields re-encode to the whole input. -/
theorem parse_write {b : List UInt8} {efs : List ExtField}
    (h : ParseExtensionFields b = .ok efs) :
    writeExtensionFields efs = b ∧ ∀ e ∈ efs, Canonical e := by
  obtain ⟨fs, r, h1, _, h3, h4, h5⟩ := parseLoop_frames b.length b [] 0 (Nat.le_refl _)
  unfold ParseExtensionFields parseExtensionFields at h
  split at h
  · rename_i efs' n heq
    simp only [Except.ok.injEq] at h
    rw [heq] at h1 h4
    simp only [List.nil_append] at h1
    subst h1 h
    rw [h4 rfl, List.append_nil] at h3
    exact ⟨h3.symm, h5⟩
  · contradiction

theorem frame_cons (e : ExtField) (ht : e.type < 65536) (hl : e.body.length + 4 < 65536) :
    ∃ a0 a1 a2 a3, e.frame = a0 :: a1 :: a2 :: a3 :: e.body ∧ beNat [a0, a1] = e.type ∧
      beNat [a2, a3] = e.body.length + 4 := by
  refine ⟨UInt8.ofNat (e.type / 256 ^ 1), UInt8.ofNat (e.type / 256 ^ 0),
    UInt8.ofNat ((e.body.length + 4) / 256 ^ 1), UInt8.ofNat ((e.body.length + 4) / 256 ^ 0),
    rfl, ?_, ?_⟩
  · have := beNat_beBytes 2 e.type; simp only [beBytes] at this
    rw [this]; exact Nat.mod_eq_of_lt (by simpa using ht)
  · have := beNat_beBytes 2 (e.body.length + 4); simp only [beBytes] at this
    rw [this]; exact Nat.mod_eq_of_lt (by simpa using hl)

theorem parseLoop_frames_canonical (efs : List ExtField) (h : ∀ e ∈ efs, Canonical e) :
    ∀ (fuel : Nat) (acc : List ExtField) (off : Nat) (r : List UInt8),
      (frames efs ++ r).length ≤ fuel → ∃ fuel', r.length ≤ fuel' ∧
      parseLoop fuel (frames efs ++ r) acc off =
        parseLoop fuel' r (acc ++ efs) (off + (frames efs).length) := by
  induction efs with
  | nil => intro fuel acc off r hf; exact ⟨fuel, by simpa [frames] using hf, by simp [frames]⟩
  | cons e es ih =>
    intro fuel acc off r hf
    obtain ⟨ht, hm, hl⟩ := h e (by simp)
    obtain ⟨a0, a1, a2, a3, hfr, h01, h23⟩ := frame_cons e ht hl
    have hfl : (frames (e :: es)) = a0 :: a1 :: a2 :: a3 :: (e.body ++ frames es) := by
      simp only [frames, List.map_cons, List.flatten_cons, hfr]; rfl
    rw [hfl] at hf ⊢
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.cons_append]
    rw [parseLoop_step fuel' a0 a1 a2 a3 _ acc off (by omega) (by omega) (by simp; omega)]
    have hd : (e.body ++ frames es ++ r).drop (beNat [a2, a3] - 4) = frames es ++ r := by
      rw [h23, Nat.add_sub_cancel, List.append_assoc, List.drop_left]
    have htk : (e.body ++ frames es ++ r).take (beNat [a2, a3] - 4) = e.body := by
      rw [h23, Nat.add_sub_cancel, List.append_assoc, List.take_left]
    rw [hd, htk, h01]
    obtain ⟨f2, hf2, heq⟩ := ih (fun x hx => h x (by simp [hx])) fuel' _ _ r
      (by simp at hf ⊢; omega)
    refine ⟨f2, hf2, ?_⟩
    rw [heq]
    have hel : (⟨e.type, e.body⟩ : ExtField) = e := rfl
    rw [hel]
    congr 1
    · simp
    · simp; omega

/-- The parser reads canonical framings back exactly. -/
theorem parse_frames {efs : List ExtField} (h : ∀ e ∈ efs, Canonical e) :
    ParseExtensionFields (frames efs) = .ok efs := by
  unfold ParseExtensionFields parseExtensionFields
  obtain ⟨f, _, heq⟩ := parseLoop_frames_canonical efs h (frames efs).length [] 0 [] (by simp)
  simp only [List.append_nil] at heq
  rw [heq]
  simp [parseLoop]

/-- The model's field parser accepts exactly the TLV framings of canonical fields. -/
theorem parse_ok_iff (b : List UInt8) (efs : List ExtField) :
    ParseExtensionFields b = .ok efs ↔ b = frames efs ∧ ∀ e ∈ efs, Canonical e := by
  constructor
  · intro h
    obtain ⟨hw, hc⟩ := parse_write h
    exact ⟨by rw [← hw, writeExtensionFields_canonical hc], hc⟩
  · rintro ⟨rfl, hc⟩
    exact parse_frames hc

/-- RFC 7822 field lengths are canonical. -/
theorem canonical_of_lengthOK {e : ExtField} (ht : e.type < 65536)
    (h : LengthOK (e.body.length + 4)) : Canonical e := by
  obtain ⟨h1, _, h3⟩ := h
  exact ⟨ht, by omega, by omega⟩

/-- Reconstruction: when `splitTrailer` succeeds, its fields and MAC rebuild the input and
the fields are canonical. It does not say that a returned MAC meets `MacOK`. -/
theorem splitTrailer_ok {b : List UInt8} {efs : List ExtField} {mac : Option (List UInt8)}
    (h : splitTrailer b = .ok (efs, mac)) :
    writeExtensionFields efs ++ mac.getD [] = b ∧ ∀ e ∈ efs, Canonical e := by
  obtain ⟨fs, r, h1, h2, h3, h4, h5⟩ := parseLoop_frames b.length b [] 0 (Nat.le_refl _)
  unfold splitTrailer parseExtensionFields at h
  revert h h1 h2 h4
  rcases parseLoop b.length b [] 0 with ⟨efs', parsed, err⟩
  intro h h1 h2 h4
  simp only [List.nil_append, Nat.zero_add] at h1 h2 h4
  subst h1 h2
  cases err with
  | none =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h4 rfl, List.append_nil] at h3
    exact ⟨by simp [← h3], h5⟩
  | some e =>
    simp only at h
    have hr : b.drop (writeExtensionFields efs').length = r := by rw [h3]; simp
    rw [hr] at h
    split at h
    · contradiction
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [writeExtensionFields], by simp⟩
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simp [h3], h5⟩
        · contradiction

/-- On MAC-free trailers that follow RFC 7822, the model returns exactly the fields. -/
theorem splitTrailer_mac_free {t : List UInt8} {efs : List ExtField}
    (h : TrailerReading t efs []) : splitTrailer t = .ok (efs, none) := by
  obtain ⟨rfl, hf, _, _⟩ := h
  have hc : ∀ e ∈ efs, Canonical e := fun e he => canonical_of_lengthOK (hf e he).1 (hf e he).2
  have hp := parse_frames hc
  unfold ParseExtensionFields at hp
  unfold splitTrailer
  simp only [List.append_nil]
  rcases hq : parseExtensionFields (frames efs) with ⟨efs', n, err⟩
  rw [hq] at hp
  cases err with
  | none => simp only [Except.ok.injEq] at hp; simp [hp]
  | some e => simp at hp

/-- Divergence (RFC-permitted receiver leniency): a 4-octet field is accepted, below the
16-octet minimum of RFC 7822 §3 (RFC 5905 §7.5 as updated). -/
theorem parse_short_field :
    ParseExtensionFields [0, 1, 0, 4] = .ok [⟨1, []⟩] ∧ ¬ LengthOK 4 := by
  refine ⟨by decide, by decide⟩

/-- Divergence (client-dependent impact): a 20-octet legacy MAC whose key ID is 20 frames
as a type-0 field of length 20, so the model reports a field and no MAC. Only the MAC
reading is valid: a field that ends the packet must be at least 28 octets. -/
theorem splitTrailer_keyid_twenty :
    let t : List UInt8 := [0, 0, 0, 20] ++ zeros 16
    TrailerReading t [] t ∧ splitTrailer t = .ok ([⟨0, zeros 16⟩], none) ∧
      ¬ TrailerReading t [⟨0, zeros 16⟩] [] := by
  decide

/-- The same for a 24-octet MAC (a SHA-1 digest) whose key ID is 24. -/
theorem splitTrailer_keyid_twentyfour :
    let t : List UInt8 := [0, 0, 0, 24] ++ zeros 20
    TrailerReading t [] t ∧ splitTrailer t = .ok ([⟨0, zeros 20⟩], none) ∧
      ¬ TrailerReading t [⟨0, zeros 20⟩] [] := by
  decide

/-- And for MACs whose key ID names an NTS field type: key ID 0x01040014 frames as a
Unique Identifier field (20 octets, a 16-octet body), so the packet is read as carrying
an NTS field
(`hasNTSField`); key ID 0x01040001 names an NTS type with an invalid length, which is
rejected before the MAC test. -/
theorem splitTrailer_keyid_nts :
    splitTrailer ([0x01, 0x04, 0, 0x14] ++ zeros 16) = .ok ([⟨0x0104, zeros 16⟩], none) ∧
      hasNTSField [⟨0x0104, zeros 16⟩] = true ∧
      (match splitTrailer ([0x01, 0x04, 0, 0x01] ++ zeros 16) with
        | .error _ => true | .ok _ => false) = true := by
  decide

/-- Divergence (structural parser): a 16-octet field followed by an MD5 MAC with key
ID 8 is a structurally valid trailer (`TrailerReading`) that the model rejects, because the
key ID frames as an 8-octet field and the digest then fails to frame. -/
theorem splitTrailer_field_then_mac :
    let t : List UInt8 := [0, 1, 0, 16] ++ zeros 12 ++ [0, 0, 0, 8] ++ List.replicate 16 0xFF
    TrailerReading t [⟨1, zeros 12⟩] ([0, 0, 0, 8] ++ List.replicate 16 0xFF) ∧
      splitTrailer t = .error .lengthInvalid := by
  decide

end Ntp.Relation
