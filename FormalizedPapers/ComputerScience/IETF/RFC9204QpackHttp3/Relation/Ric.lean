/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Ric
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Ric

/-! # `decodePrefix` and `completeEncode` against RFC 9204 §4.5.1 -/

set_option autoImplicit false

namespace ProxygenH3

/-! ## Proxygen's decoder against the RFC -/

/-- `Model.decodeRic` read in `Nat`: every `uint64_t` operation it performs is exact. -/
def natRic (M T e : Nat) : Option Nat :=
  if e = 0 then some 0
  else if M = 0 then none
  else if e > 2 * M then none
  else
    let r := (T + M) / (2 * M) * (2 * M) + e - 1
    if r > T + M then (if r < 2 * M then none else some (r - 2 * M)) else some r

/-- `Model.decodeRic` in `Nat` terms: the reconstruction `natRic`, then the `uint32_t` range check.
**Divergence D13:** a reconstructed Required Insert Count above `2^32 - 1` is rejected;
§4.5.1.1 sets no bound. -/
theorem decodeRic_nat (m i : UInt32) (w : UInt64) :
    Model.decodeRic m i w =
      match natRic (m.toNat / 32) i.toNat w.toNat with
      | some r => if r > 2 ^ 32 - 1 then .error .invalidIndex else .ok (UInt64.ofNat r)
      | none => .error .invalidIndex := by
  have hm := m.toNat_lt
  have hi := i.toNat_lt
  have hw := w.toNat_lt
  have hM : (Model.maxEntries m).toUInt64.toNat = m.toNat / 32 := by
    simp [Model.maxEntries]
  have hF : (2 * (Model.maxEntries m).toUInt64).toNat = 2 * (m.toNat / 32) := by
    rw [UInt64.toNat_mul, hM]; simp; omega
  have hV : (i.toUInt64 + (Model.maxEntries m).toUInt64).toNat = i.toNat + m.toNat / 32 := by
    rw [UInt64.toNat_add, hM]; simp; omega
  simp only [Model.decodeRic, natRic]
  by_cases h0 : w = 0
  · subst h0
    simp [bind, Except.bind, pure, Except.pure]
  have h0' : w.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by simpa using h))
  rw [ite_eq_right h0, ite_eq_right h0']
  by_cases hz : (Model.maxEntries m).toUInt64 = 0
  · have : m.toNat / 32 = 0 := by rw [← hM, hz]; rfl
    rw [ite_eq_left hz, ite_eq_left this]; rfl
  have hz' : m.toNat / 32 ≠ 0 := fun h => hz (UInt64.toNat_inj.mp (by rw [hM, h]; rfl))
  rw [ite_eq_right hz, ite_eq_right hz']
  by_cases hg : w > 2 * (Model.maxEntries m).toUInt64
  · rw [ite_eq_left hg, ite_eq_left (by rw [GT.gt, UInt64.lt_iff_toNat_lt, hF] at hg; omega)]; rfl
  have hg' : ¬ w.toNat > 2 * (m.toNat / 32) := by rw [GT.gt, UInt64.lt_iff_toNat_lt, hF] at hg; omega
  rw [ite_eq_right hg, ite_eq_right hg']
  have hFpos : 0 < 2 * (m.toNat / 32) := by omega
  obtain ⟨hW1, hW2, -⟩ := wrap_facts (i.toNat + m.toNat / 32) (2 * (m.toNat / 32)) hFpos
  have hWn : ((i.toUInt64 + (Model.maxEntries m).toUInt64) / (2 * (Model.maxEntries m).toUInt64) *
      (2 * (Model.maxEntries m).toUInt64)).toNat =
      (i.toNat + m.toNat / 32) / (2 * (m.toNat / 32)) * (2 * (m.toNat / 32)) := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, hV, hF]; exact Nat.mod_eq_of_lt (by omega)
  have hr : ((i.toUInt64 + (Model.maxEntries m).toUInt64) / (2 * (Model.maxEntries m).toUInt64) *
      (2 * (Model.maxEntries m).toUInt64) + w - 1).toNat =
      (i.toNat + m.toNat / 32) / (2 * (m.toNat / 32)) * (2 * (m.toNat / 32)) + w.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hWn]; simp; omega),
      UInt64.toNat_add, hWn, Nat.mod_eq_of_lt (by omega)]; simp
  generalize hr64 : (i.toUInt64 + (Model.maxEntries m).toUInt64) / (2 * (Model.maxEntries m).toUInt64) *
      (2 * (Model.maxEntries m).toUInt64) + w - 1 = r64 at hr ⊢
  simp only [GT.gt, UInt64.lt_iff_toNat_lt, hr, hV]
  generalize hR : (i.toNat + m.toNat / 32) / (2 * (m.toNat / 32)) * (2 * (m.toNat / 32)) +
    w.toNat - 1 = R at hr
  have hRb : R < 2 ^ 35 := by omega
  by_cases h1 : i.toNat + m.toNat / 32 < R
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : R < 2 * (m.toNat / 32)
    · rw [ite_eq_left (by rw [hF]; exact h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (by rw [hF]; exact h2), ite_eq_right h2]
      simp only [bind, Except.bind, pure, Except.pure]
      have hsub : (r64 - 2 * (Model.maxEntries m).toUInt64).toNat = R - 2 * (m.toNat / 32) := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hr, hF]; omega), hr, hF]
      rw [hsub, show Model.u32max.toNat = 2 ^ 32 - 1 from rfl]
      split
      · rfl
      · congr 1; apply UInt64.toNat_inj.mp; rw [hsub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    simp only [bind, Except.bind, pure, Except.pure, hr,
      show Model.u32max.toNat = 2 ^ 32 - 1 from rfl]
    split
    · rfl
    · congr 1; apply UInt64.toNat_inj.mp; rw [hr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Off one input class, Proxygen's reconstruction is the RFC's. -/
theorem natRic_eq_spec (M T e : Nat) (hd : ¬ (e = 1 ∧ T < M)) :
    natRic M T e = Spec.decodeRic M T e := by
  have hd' : e ≠ 1 ∨ M ≤ T := by
    by_cases h1 : e = 1
    · exact Or.inr (Nat.le_of_not_lt fun h2 => hd ⟨h1, h2⟩)
    · exact Or.inl h1
  clear hd
  simp only [natRic, Spec.decodeRic]
  by_cases h0 : e = 0
  · simp [h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases hM : M = 0
  · rw [ite_eq_left hM, ite_eq_left (by omega)]
  rw [ite_eq_right hM]
  by_cases hg : e > 2 * M
  · rw [ite_eq_left hg, ite_eq_left hg]
  rw [ite_eq_right hg, ite_eq_right hg]
  obtain ⟨hW1, hW2, hW3⟩ := wrap_facts (T + M) (2 * M) (by omega)
  generalize hW : (T + M) / (2 * M) * (2 * M) = W at hW1 hW2 hW3
  by_cases h1 : W + e - 1 > T + M
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : W + e - 1 < 2 * M
    · rw [ite_eq_left h2, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
      simp only [Option.bind_some]; rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    simp only [Option.bind_some]
    rw [ite_eq_right (by omega)]

/-- **Divergence D1.** On the excluded class, encoded Required Insert Count 1 with fewer
inserts than `MaxEntries`, Proxygen reconstructs 0 where §4.5.1.1 requires an error. -/
theorem natRic_one (M T : Nat) (hM : 0 < M) (hT : T < M) :
    natRic M T 1 = some 0 ∧ Spec.decodeRic M T 1 = none := by
  have h1 : (T + M) / (2 * M) = 0 := Nat.div_eq_of_lt (by omega)
  constructor
  · simp only [natRic]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), h1]; simp
  · simp only [Spec.decodeRic]; rw [ite_eq_right (by omega), ite_eq_right (by omega), h1]; simp

/-- Proxygen accepts Required Insert Count 0 for a nonzero encoded value exactly in case D1. -/
theorem natRic_zero_iff (M T e : Nat) (he : e ≠ 0) : natRic M T e = some 0 ↔ e = 1 ∧ T < M ∧ 0 < M := by
  constructor
  · intro h
    simp only [natRic] at h
    rw [ite_eq_right he] at h
    by_cases hM : M = 0
    · rw [ite_eq_left hM] at h; cases h
    rw [ite_eq_right hM] at h
    by_cases hg : e > 2 * M
    · rw [ite_eq_left hg] at h; cases h
    rw [ite_eq_right hg] at h
    obtain ⟨hW1, hW2, hW3⟩ := wrap_facts (T + M) (2 * M) (by omega)
    generalize hW : (T + M) / (2 * M) * (2 * M) = W at hW1 hW2 hW3 h
    by_cases h1 : W + e - 1 > T + M
    · rw [ite_eq_left h1] at h
      by_cases h2 : W + e - 1 < 2 * M
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h; simp at h; exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right h1] at h; simp at h; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨rfl, hT, hM⟩; exact (natRic_one M T hM hT).1

/-- Proxygen's Base equals §4.5.1.2's whenever that Base is below `2^32 - 1`. **Divergence D11:**
a Base of `2^32 - 1` or more is rejected, although the RFC allows any Base, for instance in a field
section without dynamic references. -/
theorem decodeBase_spec (ric : UInt64) (neg : Bool) (delta : UInt64) (hr : ric.toNat ≤ 2 ^ 32 - 1) :
    Model.decodeBase ric neg delta =
      match Spec.decodeBase ric.toNat neg delta.toNat with
      | some b => if b < 2 ^ 32 - 1 then .ok (UInt32.ofNat b) else .error .invalidIndex
      | none => .error .invalidIndex := by
  have hd := delta.toNat_lt
  have hu : Model.u32max.toNat = 2 ^ 32 - 1 := rfl
  cases neg
  · have hcond : (delta > Model.u32max ∨ ric ≥ Model.u32max - delta) ↔
        ¬ ric.toNat + delta.toNat < 2 ^ 32 - 1 := by
      constructor
      · rintro (h | h)
        · rw [GT.gt, UInt64.lt_iff_toNat_lt, hu] at h; omega
        · by_cases hd' : delta.toNat ≤ 2 ^ 32 - 1
          · rw [GE.ge, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by
              rw [UInt64.le_iff_toNat_le, hu]; exact hd'), hu] at h; omega
          · omega
      · intro h
        by_cases hd' : delta.toNat ≤ 2 ^ 32 - 1
        · right; rw [GE.ge, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by
            rw [UInt64.le_iff_toNat_le, hu]; exact hd'), hu]; omega
        · left; rw [GT.gt, UInt64.lt_iff_toNat_lt, hu]; omega
    simp only [Model.decodeBase, Spec.decodeBase, Bool.false_eq_true, ite_false]
    by_cases h : ric.toNat + delta.toNat < 2 ^ 32 - 1
    · rw [ite_eq_right (fun hc => (hcond.mp hc) h), ite_eq_left h]
      congr 1; apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_add, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (a := ric.toNat + delta.toNat) (by omega)]
    · rw [ite_eq_left (hcond.mpr h), ite_eq_right h]; rfl
  · simp only [Model.decodeBase, Spec.decodeBase, ite_true]
    by_cases hc : ric.toNat ≤ delta.toNat
    · rw [ite_eq_left (show delta ≥ ric from UInt64.le_iff_toNat_le.mpr hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (fun h => hc (UInt64.le_iff_toNat_le.mp h)), ite_eq_right hc]
      show Except.ok _ = if ric.toNat - delta.toNat - 1 < 2 ^ 32 - 1 then _ else _
      rw [ite_eq_left (by omega)]
      congr 1; apply UInt32.toNat_inj.mp
      have h1 : (ric - delta).toNat = ric.toNat - delta.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      have h2 : (ric - delta - 1).toNat = ric.toNat - delta.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; simp; omega), h1]; simp
      rw [UInt64.toNat_toUInt32, UInt32.toNat_ofNat', h2]

/-- **Prefix round trip.** Proxygen's decoder recovers the Required Insert Count and Base that
Proxygen's encoder sends, whenever the Required Insert Count lies in the §4.5.1.1 window around
the decoder's insert count and the Base is below `2^32 - 1`. `h0` excludes Required Insert Count
0: then the encoder sends Delta Base 0 whatever the Base (`Model.encodePrefix`,
`ric_zero_prefix`), which RFC 9204 §4.5.1.2 permits for a field section without dynamic
references, so there is no Base to recover. -/
theorem prefix_roundtrip (maxTableSize insertCount ric base : UInt32)
    (hM : 0 < maxTableSize.toNat / 32) (h0 : 0 < ric.toNat)
    (hle : ric.toNat ≤ insertCount.toNat + maxTableSize.toNat / 32)
    (hgt : insertCount.toNat < ric.toNat + maxTableSize.toNat / 32)
    (hb : base.toNat < 2 ^ 32 - 1) :
    Model.decodeRic maxTableSize insertCount (Model.encodePrefix maxTableSize ric base).1 =
        .ok ric.toUInt64 ∧
    Model.decodeBase ric.toUInt64 (Model.encodePrefix maxTableSize ric base).2.1
        (Model.encodePrefix maxTableSize ric base).2.2 = .ok base := by
  have hm := maxTableSize.toNat_lt
  have hric := ric.toNat_lt
  have hF : (2 * Model.maxEntries maxTableSize).toNat = 2 * (maxTableSize.toNat / 32) := by
    rw [UInt32.toNat_mul]; simp [Model.maxEntries, UInt32.toNat_div]; omega
  have hwire : ((ric % (2 * Model.maxEntries maxTableSize) + 1).toUInt64).toNat =
      Spec.encodeRic (maxTableSize.toNat / 32) ric.toNat := by
    simp only [UInt32.toNat_toUInt64, Spec.encodeRic]
    rw [ite_eq_right (by omega), UInt32.toNat_add, UInt32.toNat_mod, hF]
    simp only [UInt32.reduceToNat]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt ric.toNat (show 0 < 2 * (maxTableSize.toNat / 32) by omega); omega)
  have hne : ric ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hspec := spec_decode_encode _ _ _ hM h0 hle hgt
  have hdiv : ¬ (Spec.encodeRic (maxTableSize.toNat / 32) ric.toNat = 1 ∧
      insertCount.toNat < maxTableSize.toNat / 32) := by
    rintro ⟨h1, h2⟩
    simp only [Spec.encodeRic] at h1; rw [ite_eq_right (by omega)] at h1
    have hq := Nat.div_add_mod ric.toNat (2 * (maxTableSize.toNat / 32))
    have : ric.toNat / (2 * (maxTableSize.toNat / 32)) ≠ 0 := by
      intro hz; rw [hz] at hq; omega
    have : 2 * (maxTableSize.toNat / 32) ≤ 2 * (maxTableSize.toNat / 32) *
        (ric.toNat / (2 * (maxTableSize.toNat / 32))) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)
    omega
  have hric_ok : Model.decodeRic maxTableSize insertCount
      (ric % (2 * Model.maxEntries maxTableSize) + 1).toUInt64 = .ok ric.toUInt64 := by
    rw [decodeRic_nat, hwire, natRic_eq_spec _ _ _ hdiv, hspec]
    dsimp only
    rw [ite_eq_right (by omega)]
    congr 1; apply UInt64.toNat_inj.mp; simp
  simp only [Model.encodePrefix, hne, ite_false]
  by_cases hgtb : ric > base
  · rw [ite_eq_left hgtb]
    refine ⟨hric_ok, ?_⟩
    have hgtb' : base.toNat < ric.toNat := UInt32.lt_iff_toNat_lt.mp hgtb
    rw [decodeBase_spec _ _ _ (by simp; omega)]
    simp only [Spec.decodeBase, ite_true, UInt32.toNat_toUInt64]
    have h1 : (ric - base).toNat = ric.toNat - base.toNat :=
      UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
    have h2 : (ric - base - 1).toNat = ric.toNat - base.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h1]; simp; omega), h1]; simp
    rw [h2, ite_eq_right (by omega)]
    show (if ric.toNat - (ric.toNat - base.toNat - 1) - 1 < 2 ^ 32 - 1 then _ else _) = _
    rw [ite_eq_left (by omega)]
    congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.toNat_ofNat']; omega
  · rw [ite_eq_right hgtb]
    refine ⟨hric_ok, ?_⟩
    have hle' : ric.toNat ≤ base.toNat := by
      have := hgtb; rw [GT.gt, UInt32.lt_iff_toNat_lt] at this; omega
    rw [decodeBase_spec _ _ _ (by simp; omega)]
    simp only [Spec.decodeBase, Bool.false_eq_true, ite_false, UInt32.toNat_toUInt64]
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact hle')]
    rw [ite_eq_left (by omega)]
    congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.toNat_ofNat']; omega

end ProxygenH3
