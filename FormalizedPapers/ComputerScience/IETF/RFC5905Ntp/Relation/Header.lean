/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.Packet
import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Spec.Header
import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Relation.ExtField

/-!
# Relation: the `packet.go` header codec and packet parse vs RFC 5905 §7.3

`readHeader` reads the Figure 8 fields at their RFC offsets and `putHeader` writes them
back unchanged (`readHeader_decode`, `putHeader_readHeader`). A parsed packet
re-serializes to its input (`unmarshal_reconstruct`), so `AssociatedData n` is exactly
the octets before field `n` (`associatedData_prefix`): the RFC 8915 §5.6 "A" input.
-/

namespace Ntp.Relation

open Ntp Ntp.Spec Ntp.Go

/-- The spec header a model packet denotes; timestamps join their second and fraction
words. -/
def Packet.toSpec (p : Packet) : Header :=
  { leap := p.settings.toNat / 64, version := p.settings.toNat / 8 % 8,
    mode := p.settings.toNat % 8, stratum := p.stratum.toNat, poll := p.poll.toNat,
    precision := p.precision.toNat, rootDelay := p.rootDelay,
    rootDispersion := p.rootDispersion, refId := p.referenceID,
    refTs := p.refTimeSec * 2 ^ 32 + p.refTimeFrac,
    orgTs := p.origTimeSec * 2 ^ 32 + p.origTimeFrac,
    recTs := p.rxTimeSec * 2 ^ 32 + p.rxTimeFrac,
    xmtTs := p.txTimeSec * 2 ^ 32 + p.txTimeFrac }

/-- The `uint8` shifts of `ValidSettingsFormat` extract LI, VN and Mode as Figure 8
lays them out. -/
theorem settings_fields : ∀ s : UInt8,
    (s >>> 6).toNat = s.toNat / 64 ∧ ((s <<< 2) >>> 5).toNat = s.toNat / 8 % 8 ∧
      ((s <<< 5) >>> 5).toNat = s.toNat % 8 :=
  forall_uint8 (by decide +kernel)

/-- `ValidSettingsFormat` accepts exactly LI ∈ {0, 3}, VN ∈ [1, 4] and client mode. -/
theorem validSettingsFormat_iff : ∀ s : UInt8, validSettingsFormat s = true ↔
    (s.toNat / 64 = 0 ∨ s.toNat / 64 = 3) ∧ 1 ≤ s.toNat / 8 % 8 ∧ s.toNat / 8 % 8 ≤ 4 ∧
      s.toNat % 8 = modeClient :=
  forall_uint8 (by decide +kernel)

/-- The Go responder's reply shape: LI 0 (RFC 5905 §14 Figure 31 sends the server's own LI;
divergence 11), the request's VN, and server mode. -/
theorem responseSettings_fields : ∀ s : UInt8,
    (responseSettings s).toNat / 64 = 0 ∧
      (responseSettings s).toNat / 8 % 8 = s.toNat / 8 % 8 ∧
      (responseSettings s).toNat % 8 = modeServer :=
  forall_uint8 (by decide +kernel)

theorem beNat_append (l₁ l₂ : List UInt8) :
    beNat (l₁ ++ l₂) = beNat l₁ * 256 ^ l₂.length + beNat l₂ := by
  induction l₁ with
  | nil => simp [beNat]
  | cons b bs ih =>
    simp only [List.cons_append, beNat, List.length_append, ih, Nat.pow_add]
    rw [Nat.add_mul, Nat.mul_assoc]; omega

theorem take_one_drop (l : List UInt8) : ∀ (i : Nat), i < l.length →
    (l.drop i).take 1 = [l.getD i 0] := by
  induction l with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => simp
    | succ i => simp only [List.drop_succ_cons, List.getD_cons_succ]; exact ih i (by simp at h; omega)

theorem field_one (b : List UInt8) (i : Nat) (h : i < b.length) :
    field b i 1 = (b.getD i 0).toNat := by
  simp [field, take_one_drop b i h, beNat]

theorem field_eight (b : List UInt8) (i : Nat) (h : i + 8 ≤ b.length) :
    field b i 8 = be32At b i * 2 ^ 32 + be32At b (i + 4) := by
  unfold field be32At
  rw [show (8 : Nat) = 4 + 4 from rfl, EdenNfs.take_add_eq, beNat_append, List.drop_drop]
  rw [show ((List.drop (i + 4) b).take 4).length = 4 by simp; omega]

/-- Consecutive 32-bit words, written back where they were read, give the octets. -/
theorem words_roundtrip (b : List UInt8) : ∀ (n i : Nat), i + 4 * n ≤ b.length →
    ((List.range' i n 4).map (fun j => beBytes 4 (be32At b j))).flatten =
      (b.drop i).take (4 * n) := by
  intro n
  induction n with
  | zero => intro i _; simp
  | succ n ih =>
    intro i h
    rw [List.range'_succ, List.map_cons, List.flatten_cons, ih (i + 4) (by omega),
      show 4 * (n + 1) = 4 + 4 * n by omega, EdenNfs.take_add_eq, List.drop_drop]
    congr 1
    unfold be32At
    have hl : ((b.drop i).take 4).length = 4 := by simp; omega
    have := beBytes_beNat ((b.drop i).take 4)
    rw [hl] at this
    exact this

theorem take_four (l : List UInt8) (h : 4 ≤ l.length) :
    [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0] = l.take 4 := by
  match l, h with
  | a :: b :: c :: d :: rest, _ => rfl

/-- `readHeader` reads the Figure 8 fields: the spec decoder agrees on every input of at
least 48 octets. -/
theorem readHeader_decode (b : List UInt8) (h : 48 ≤ b.length) (p : Packet) :
    decodeHeader b = some (Packet.toSpec (p.readHeader b)) := by
  unfold decodeHeader
  rw [ite_eq_right (by omega)]
  simp only [field_one b 0 (by omega), field_one b 1 (by omega), field_one b 2 (by omega),
    field_one b 3 (by omega), field_eight b 16 (by omega), field_eight b 24 (by omega),
    field_eight b 32 (by omega), field_eight b 40 (by omega)]
  rfl

/-- `putHeader` writes back the header octets `readHeader` read. -/
theorem putHeader_readHeader (b : List UInt8) (h : 48 ≤ b.length) (p : Packet) :
    (p.readHeader b).putHeader = b.take 48 := by
  have hw := words_roundtrip b 11 4 (by omega)
  have hs : (p.readHeader b).putHeader =
      [b.getD 0 0, b.getD 1 0, b.getD 2 0, b.getD 3 0] ++
        ((List.range' 4 11 4).map (fun j => beBytes 4 (be32At b j))).flatten := by
    simp only [Packet.putHeader, Packet.readHeader, List.append_assoc]
    rfl
  rw [hs, hw, take_four b (by omega), ← EdenNfs.take_add_eq]

/-- A parsed packet is its input: header, fields as written back, then the MAC. -/
theorem unmarshal_reconstruct {b : List UInt8} {p : Packet}
    (h : unmarshalBinary b = .ok p) :
    p.putHeader ++ writeExtensionFields p.extensionFields ++ p.mac.getD [] = b ∧
      ∀ e ∈ p.extensionFields, Canonical e := by
  unfold unmarshalBinary at h
  split at h
  · contradiction
  · rename_i hlen
    have h48 : 48 ≤ b.length := by unfold packetSizeBytes at hlen; omega
    split at h
    · rename_i heq
      simp only [Except.ok.injEq] at h
      subst h
      have hz : (Packet.zero.readHeader b).extensionFields = [] := rfl
      have hm : (Packet.zero.readHeader b).mac = none := rfl
      rw [hz, hm, putHeader_readHeader b h48]
      unfold packetSizeBytes at heq
      simp [writeExtensionFields, List.take_of_length_le (by omega : b.length ≤ 48)]
    · split at h
      · rename_i efs mac hs
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hw, hc⟩ := splitTrailer_ok hs
        refine ⟨?_, hc⟩
        have hp : ({ Packet.zero.readHeader b with extensionFields := efs, mac := mac } :
            Packet).putHeader = (Packet.zero.readHeader b).putHeader := rfl
        simp only [hp, putHeader_readHeader b h48, List.append_assoc, hw]
        exact List.take_append_drop 48 b
      · contradiction

theorem findSome_checkBodySize_none {efs : List ExtField} (h : ∀ e ∈ efs, Canonical e) :
    efs.findSome? checkBodySize = none := by
  rw [List.findSome?_eq_none_iff]
  intro e he
  obtain ⟨_, hm, hl⟩ := h e he
  unfold checkBodySize extensionMaxBodySize
  rw [ite_eq_right (by omega)]

/-- `AssociatedData n` of a parsed packet is the input up to the start of field `n`. -/
theorem associatedData_prefix {b : List UInt8} {p : Packet} {n : Nat}
    (h : unmarshalBinary b = .ok p) (hn : n ≤ p.extensionFields.length) :
    ∃ ad, p.associatedData n = .ok ad ∧
      ad ++ writeExtensionFields (p.extensionFields.drop n) ++ p.mac.getD [] = b := by
  obtain ⟨hb, hc⟩ := unmarshal_reconstruct h
  refine ⟨p.putHeader ++ writeExtensionFields (p.extensionFields.take n), ?_, ?_⟩
  · unfold Packet.associatedData
    rw [ite_eq_right (by omega), findSome_checkBodySize_none
      (fun e he => hc e (List.mem_of_mem_take he))]
  · rw [← hb, List.append_assoc, List.append_assoc, ← List.append_assoc
      (writeExtensionFields _), ← writeExtensionFields_append, List.take_append_drop,
      List.append_assoc]

end Ntp.Relation
