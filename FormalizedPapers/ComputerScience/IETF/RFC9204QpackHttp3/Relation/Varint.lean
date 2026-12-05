/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Varint

/-!
# `decodeQuicInteger` against RFC 9000 §16

From `Quic.Relation.decodeQuicInteger_eq_readVarint`, which covers the default `atMost` of 8,
and the two `atMost` checks of the transcription.
-/

set_option autoImplicit false

namespace ProxygenH3

private theorem length_le_eight : ∀ n : Fin 256,
    ((1 : UInt8) <<< ((UInt8.ofNat n.val >>> 6) &&& 0x03)).toNat ≤ 8 := by decide +kernel

/-- With `atMost` between 1 and 8, `Quic.Mvfst.decodeQuicInteger` rejects exactly the integers
longer than `atMost` octets that it reads with the default `atMost` of 8. -/
theorem mvfst_atMost (bs : List UInt8) (a : UInt64) (h1 : 1 ≤ a.toNat) (h8 : a.toNat ≤ 8) :
    Quic.Mvfst.decodeQuicInteger bs a =
      (Quic.Mvfst.decodeQuicInteger bs).bind fun r => if a.toNat < r.1.2 then none else some r := by
  have ha : ¬ a = 0 := fun h => by rw [h] at h1; simp at h1
  have hb := length_le_eight ⟨(bs.headD 0).toNat, (bs.headD 0).toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at hb
  unfold Quic.Mvfst.decodeQuicInteger
  by_cases hl : bs.length < 1
  · rw [ite_eq_left (show a = 0 ∨ bs.length < 1 from Or.inr hl),
      ite_eq_left (show (8 : UInt64) = 0 ∨ bs.length < 1 from Or.inr hl)]; rfl
  rw [ite_eq_right (show ¬ (a = 0 ∨ bs.length < 1) from fun h => h.elim ha hl),
    ite_eq_right (show ¬ ((8 : UInt64) = 0 ∨ bs.length < 1) from fun h => h.elim (by decide) hl)]
  dsimp only
  by_cases h0 : (bs.headD 0 >>> 6) &&& 0x03 = 0
  · rw [ite_eq_left h0, ite_eq_left h0, Option.bind_some, ite_eq_right (show ¬ a.toNat < 1 by omega)]
  rw [ite_eq_right h0, ite_eq_right h0]
  generalize (1 : UInt8) <<< ((bs.headD 0 >>> 6) &&& 0x03) = B at hb ⊢
  have h8' : ¬ (8 : UInt64) < B.toUInt64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; exact Nat.not_lt.mpr hb
  have hlt : a < B.toUInt64 ↔ a.toNat < B.toNat := by rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]
  by_cases hc : bs.length < B.toNat
  · rw [ite_eq_left (show bs.length < B.toNat ∨ a < B.toUInt64 from Or.inl hc),
      ite_eq_left (show bs.length < B.toNat ∨ (8 : UInt64) < B.toUInt64 from Or.inl hc)]; rfl
  rw [ite_eq_right (show ¬ (bs.length < B.toNat ∨ (8 : UInt64) < B.toUInt64) from
    fun h => h.elim hc h8'), Option.bind_some]
  by_cases ht : a.toNat < B.toNat
  · rw [ite_eq_left (show bs.length < B.toNat ∨ a < B.toUInt64 from Or.inr (hlt.mpr ht)),
      ite_eq_left ht]
  · rw [ite_eq_right (show ¬ (bs.length < B.toNat ∨ a < B.toUInt64) from
      fun h => h.elim hc (fun h' => ht (hlt.mp h'))), ite_eq_right ht]

/-- `decodeQuicInteger` returns the RFC 9000 §16 value and length, or `none` when the octets or
the `atMost` budget end inside the integer. -/
theorem decodeQuicInteger_eq (bs : List UInt8) (atMost : Nat) :
    Model.decodeQuicInteger bs atMost =
      match Spec.varint bs with
      | some (v, n) => if atMost < n then none else some (UInt64.ofNat v, n)
      | none => none := by
  unfold Model.decodeQuicInteger
  by_cases h0 : atMost = 0
  · subst h0
    have hn : Quic.Mvfst.decodeQuicInteger bs (UInt64.ofNat (min 0 8)) = none := by
      unfold Quic.Mvfst.decodeQuicInteger; rw [ite_eq_left (Or.inl (by decide))]
    rw [hn]
    cases h : Spec.varint bs with
    | none => rfl
    | some p =>
      obtain ⟨v, n⟩ := p
      obtain ⟨h1, -, -⟩ := varint_length h
      dsimp only; rw [ite_eq_left (show 0 < n from h1)]; rfl
  have hm : (UInt64.ofNat (min atMost 8)).toNat = min atMost 8 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [mvfst_atMost bs _ (by omega) (by omega), Quic.Relation.decodeQuicInteger_eq_readVarint]
  cases hr : Quic.Spec.readVarint bs with
  | none =>
    have hv : Spec.varint bs = none := by unfold Spec.varint; rw [hr]; rfl
    rw [hv]; rfl
  | some r =>
    obtain ⟨v, rest⟩ := r
    have hv : Spec.varint bs = some (v, bs.length - rest.length) := by
      unfold Spec.varint; rw [hr]; rfl
    obtain ⟨-, h8, -⟩ := varint_length hv
    rw [hv]
    simp only [Option.map_some, Option.bind_some, hm]
    by_cases hlt : atMost < bs.length - rest.length
    · rw [ite_eq_left (show min atMost 8 < bs.length - rest.length by omega), ite_eq_left hlt]; rfl
    · rw [ite_eq_right (show ¬ min atMost 8 < bs.length - rest.length by omega), ite_eq_right hlt]; rfl

end ProxygenH3
