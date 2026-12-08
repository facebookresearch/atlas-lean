/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Table

/-!
# The decoder table against RFC 9204 §3.2 and §2.2.3

`HeaderTable`'s invariant and its theorems are those of RFC9113Http2Hpack, exported here:
`ProxygenH2.Inv`, `bytes32_toNat`, `add_spec` (insertion refines RFC 7541 §4.4 and fails exactly
for an entry larger than the capacity) and `setCapacity_spec`. This module relates the decoder's
`evict` override and the QPACK table to RFC 9204.
-/

set_option autoImplicit false

namespace ProxygenH3

export ProxygenH2 (Inv bytes32_toNat add_spec setCapacity_spec)

/-- The decoder table `m` represents `s`. -/
structure Rel (m : Model.QTable) (s : Spec.QTable) : Prop where
  inv : Inv m.tbl
  entries : m.tbl.entries = s.entries
  inserts : m.insertCount.toNat = s.inserts
  capacity : m.tbl.capacity.toNat = s.capacity
  live : s.entries.length ≤ s.inserts

theorem qevict_eq (needed desired : UInt32) (t : Model.Table) (ht : Inv t)
    (hn : needed.toNat ≤ desired.toNat) (hd : desired.toNat ≤ t.capacity.toNat)
    (hg : desired.toNat < t.bytes.toNat + needed.toNat) :
    Model.qevict needed desired t = Model.evict needed desired t := by
  have hf := ht.fits
  have hc := ht.cap
  have hb := ht.bytes
  have hsum : (t.bytes + needed).toNat = t.bytes.toNat + needed.toNat := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  unfold Model.qevict Model.canEvictD
  rw [ite_eq_right]
  intro h
  rcases h with h | h
  · rw [UInt32.lt_iff_toNat_lt, hsum] at h; omega
  · simp only [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at h
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hsum]; omega), hsum] at h
    omega

/-- With the decoder's `evict` override, `HeaderTable::add` behaves as the HPACK transcription. -/
theorem addQ_eq_add (h : Header) (t : Model.Table) (ht : Inv t) (hs : h.size < 2 ^ 32) :
    Model.addQ h t = Model.add h t := by
  have hb := bytes32_toNat h hs
  unfold Model.addQ Model.add
  by_cases hgt : Model.bytes32 h > t.capacity
  · rw [ite_eq_left hgt, ite_eq_left hgt]
  rw [ite_eq_right hgt, ite_eq_right hgt]
  have hle : h.size ≤ t.capacity.toNat := by
    simp only [GT.gt, UInt32.lt_iff_toNat_lt, hb, Nat.not_lt] at hgt; exact hgt
  by_cases he : t.bytes + Model.bytes32 h > t.capacity
  · have hsum : (t.bytes + Model.bytes32 h).toNat = t.bytes.toNat + h.size := by
      rw [UInt32.toNat_add, hb]; exact Nat.mod_eq_of_lt (by have := ht.fits; have := ht.cap; have := ht.bytes; omega)
    rw [ite_eq_left he, ite_eq_left he,
      qevict_eq _ _ _ ht (by rw [hb]; exact hle) (Nat.le_refl _)
        (by rw [GT.gt, UInt32.lt_iff_toNat_lt, hsum] at he; rw [hb]; exact he)]
  · rw [ite_eq_right he, ite_eq_right he]

theorem evictLoop_noop (needed desired : UInt32) (t : Model.Table)
    (h : ¬ (t.size > 0 ∧ t.bytes + needed > desired)) : Model.evictLoop needed desired t = t := by
  rw [Model.evictLoop]; exact dite_eq_right h

/-- With the decoder's `evict` override, `HeaderTable::setCapacity` behaves as the HPACK
transcription. -/
theorem setCapacityQ_eq (c : UInt32) (t : Model.Table) (ht : Inv t) :
    Model.setCapacityQ c t = Model.setCapacity c t := by
  have hf := ht.fits
  have hb := ht.bytes
  have hcap := ht.cap
  have hq : Model.qevict 0 c t = Model.evict 0 c t := by
    have h0 : (t.bytes + 0) = t.bytes := by simp
    by_cases hg : c.toNat < t.bytes.toNat
    · unfold Model.qevict Model.canEvictD
      rw [ite_eq_right]
      rintro (h | h)
      · rw [h0, UInt32.lt_iff_toNat_lt] at h; omega
      · simp only [decide_eq_false_iff_not, UInt32.le_iff_toNat_le, h0] at h
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega)] at h; omega
    · have hn : Model.evictLoop 0 c t = t := evictLoop_noop _ _ _ (by
        rintro ⟨-, h⟩; rw [h0, GT.gt, UInt32.lt_iff_toNat_lt] at h; omega)
      unfold Model.qevict Model.evict
      rw [hn]
      by_cases he : t.bytes.toNat = c.toNat
      · rw [ite_eq_right]
        rintro (h | h)
        · rw [h0, UInt32.lt_iff_toNat_lt] at h; omega
        · simp only [Model.canEvictD, decide_eq_false_iff_not, UInt32.le_iff_toNat_le, h0] at h
          rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega)] at h; omega
      · rw [ite_eq_left (Or.inl (by rw [h0, UInt32.lt_iff_toNat_lt]; omega))]; simp
  unfold Model.setCapacityQ Model.setCapacity
  rw [hq]

/-- For related tables, an entry below 2^32 octets, and an insert count below 2^32 − 1,
`QPACKHeaderTable::add` performs §3.2.2 insertion: it succeeds exactly when the entry fits,
counts the insert, and refuses an oversized entry. -/
theorem qadd_spec (h : Header) (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s)
    (hs : h.size < 2 ^ 32) (hi : m.insertCount.toNat < 2 ^ 32 - 1) :
    match Spec.qinsert s h with
    | some s' => (Model.qadd h m).2 = true ∧ Rel (Model.qadd h m).1 s'
    | none => (Model.qadd h m).2 = false := by
  have hne : m.insertCount ≠ 0xFFFFFFFF := fun e => by rw [e] at hi; simp at hi
  obtain ⟨a2, a3, a1, a4⟩ := add_spec h m.tbl hr.inv hs
  unfold Model.qadd Spec.qinsert
  rw [ite_eq_right hne, addQ_eq_add h m.tbl hr.inv hs]
  by_cases hle : h.size ≤ s.capacity
  · rw [ite_eq_left hle]
    have ht : (Model.add h m.tbl).2 = true := a1.mpr (by rw [hr.capacity]; exact hle)
    refine ⟨ht, ⟨a3, ?_, ?_, ?_, ?_⟩⟩
    · rw [a2, hr.capacity, hr.entries]; unfold ProxygenH2.Spec.insert; rw [ite_eq_left hle]
    · have := hr.inserts
      simp only [ht, ite_true]; rw [UInt32.toNat_add]; simp; omega
    · rw [a4, hr.capacity]
    · simp only [List.length_cons]
      have := (evictTo_prefix (s.capacity - h.size) s.entries).length_le
      have := hr.live; omega
  · rw [ite_eq_right hle]
    dsimp only
    cases hc : (Model.add h m.tbl).2
    · rfl
    · exact absurd (by rw [← hr.capacity]; exact a1.mp hc) hle

/-- `setCapacity` performs §3.2.2 eviction for any capacity below `2^31`. -/
theorem qsetCapacity_spec (c : UInt32) (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s)
    (hc : c.toNat < 2 ^ 31) :
    Rel ⟨(Model.setCapacityQ c m.tbl).1, m.insertCount⟩ ⟨Spec.evictTo c.toNat s.entries, s.inserts, c.toNat⟩ := by
  obtain ⟨-, e2, e3, e4⟩ := setCapacity_spec c m.tbl hr.inv hc
  rw [setCapacityQ_eq c m.tbl hr.inv]
  refine ⟨e4, by rw [e2, hr.entries], hr.inserts, by rw [e3], ?_⟩
  show (Spec.evictTo c.toNat s.entries).length ≤ s.inserts
  have := (evictTo_prefix c.toNat s.entries).length_le
  have := hr.live; omega

theorem ofInt_toNat (x : Int) : (UInt32.ofInt x).toNat = (x % 4294967296).toNat := by
  have h : UInt32.ofInt x = UInt32.ofNat (x % 4294967296).toNat := by simp [UInt32.ofInt]
  rw [h, UInt32.toNat_ofNat']
  have h1 := Int.emod_nonneg x (show (4294967296 : Int) ≠ 0 by decide)
  have h2 := Int.emod_lt x (show (4294967296 : Int) ≠ 0 by decide)
  omega

theorem isValid_iff (t : Model.Table) (ht : Inv t) (i : UInt32) :
    Model.isValid t i = true ↔ 0 < i.toNat ∧ i.toNat ≤ t.entries.length := by
  unfold Model.isValid
  simp [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, ht.size]

theorem len_lt (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s) :
    s.entries.length < 2 ^ 26 := by
  have := length_le_tableSize m.tbl.entries
  have := hr.inv.fits; have := hr.inv.cap; rw [hr.entries] at *; omega

theorem u64_succ (w : UInt64) (hw : w.toNat ≤ 2 ^ 64 - 2) : (w + 1).toNat = w.toNat + 1 := by
  rw [UInt64.toNat_add]; simp; omega

/-- Encoder instructions resolve relative indexes exactly as §3.2.5 and §2.2.3 require. -/
theorem encoderRef_eq (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s) (w : UInt64)
    (hw : w.toNat ≤ 2 ^ 64 - 2) : Model.encoderRef m w = Spec.encoderRef s w.toNat := by
  have hL := len_lt m s hr
  have hlive := hr.live
  have h1 := u64_succ w hw
  have hu : Model.u32max.toNat = 2 ^ 32 - 1 := rfl
  have hrel := hr.entries
  unfold Model.encoderRef Model.fieldRef Model.decoderIsValid Model.qIsValid Model.getDynamic
    Spec.encoderRef Spec.entryAt
  simp only [Bool.false_eq_true, ite_false, GT.gt, UInt32.lt_iff_toNat_lt, UInt32.toNat_zero,
    Nat.lt_irrefl]
  by_cases hv : w.toNat + 1 ≤ s.entries.length
  · have hsmall : ¬ Model.u32max < w + 1 := by rw [UInt64.lt_iff_toNat_lt, h1, hu]; omega
    have h32 : ((w + 1).toUInt32).toNat = w.toNat + 1 := by
      rw [UInt64.toNat_toUInt32, h1]; omega
    rw [ite_eq_right hsmall]
    rw [ite_eq_left (by rw [isValid_iff _ hr.inv, ofInt_toNat, h32, hrel]; exact ⟨by omega, by omega⟩)]
    rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩, h32, hrel]
    congr 1; omega
  · have hsp : ∀ x : Option Header, (if w.toNat < s.inserts then
          (if s.inserts - 1 - w.toNat < s.inserts ∧
            s.inserts - s.entries.length ≤ s.inserts - 1 - w.toNat then x else none) else none) = none := by
      intro x; split
      · rw [ite_eq_right (fun ⟨_, h⟩ => by omega)]
      · rfl
    rw [hsp]
    by_cases hsmall : Model.u32max < w + 1
    · rw [ite_eq_left hsmall]; rfl
    · rw [ite_eq_right hsmall]
      have hsm : w.toNat + 1 ≤ 2 ^ 32 - 1 := by rw [UInt64.lt_iff_toNat_lt, h1, hu] at hsmall; omega
      have h32 : ((w + 1).toUInt32).toNat = w.toNat + 1 := by
        rw [UInt64.toNat_toUInt32, h1]; omega
      rw [ite_eq_right (by rw [isValid_iff _ hr.inv, ofInt_toNat, h32, hrel]; exact fun ⟨h1, h2⟩ => by omega)]

/-- Proxygen resolves every field-line reference that §3.2.5-3.2.6, §4.5.1.2 and §2.2.3 accept
to the same entry. -/
theorem fieldRef_complete (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s) (base : UInt32)
    (post : Bool) (w : UInt64) (ric : Nat) (h : Header)
    (hs : Spec.fieldRef s ric base.toNat post w.toNat = some h) :
    Model.fieldRef m base post w = some h := by
  have hL := len_lt m s hr
  have hlive := hr.live
  have hIC := hr.inserts
  have hICb := m.insertCount.toNat_lt
  have hu : Model.u32max.toNat = 2 ^ 32 - 1 := rfl
  have hrel := hr.entries
  have hB := base.toNat_lt
  obtain ⟨a, ha, haR, haI, haL, hget⟩ := spec_fieldRef_some hs
  have h1 : (w + 1).toNat = w.toNat + 1 := by
    rw [UInt64.toNat_add]; simp
    cases post <;> simp at ha <;> omega
  have hsmall : ¬ (w + 1 > Model.u32max) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, h1, hu]; cases post <;> simp at ha <;> omega
  have h32 : (w + 1).toUInt32.toNat = w.toNat + 1 := by
    rw [UInt64.toNat_toUInt32, h1]; cases post <;> simp at ha <;> omega
  unfold Model.fieldRef Model.decoderIsValid Model.qIsValid Model.getDynamic
  rw [ite_eq_right hsmall]
  cases post
  · obtain ⟨hwB, rfl⟩ : w.toNat < base.toNat ∧ a = base.toNat - 1 - w.toNat := by simpa using ha
    have hBpos : base > 0 := by rw [GT.gt, UInt32.lt_iff_toNat_lt]; simp; omega
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_left hBpos, ite_eq_left (by
      rw [isValid_iff _ hr.inv, ofInt_toNat, h32, hrel]; exact ⟨by omega, by omega⟩), ite_eq_left hBpos]
    have e1 : (base - (w + 1).toUInt32).toNat = base.toNat - (w.toNat + 1) := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h32]; omega), h32]
    have e2 : (base - (w + 1).toUInt32 + 1).toNat = base.toNat - w.toNat := by
      rw [UInt32.toNat_add, e1]; simp; omega
    have e3 : (m.insertCount - (base - (w + 1).toUInt32 + 1) + 1).toNat =
        s.inserts - (base.toNat - w.toNat) + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e2]; omega),
        e2, hIC]; simp; omega
    rw [e3, hrel, ← hget]; congr 1; omega
  · obtain rfl : a = base.toNat + w.toNat := by simpa using ha
    have hsum : (base.toUInt64 + (w + 1)).toNat = base.toNat + w.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; simp; omega
    have hsmall2 : ¬ (base.toUInt64 + (w + 1) > Model.u32max) := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, hsum, hu]; omega
    have hb32 : (base.toUInt64 + (w + 1)).toUInt32.toNat = base.toNat + w.toNat + 1 := by
      rw [UInt64.toNat_toUInt32, hsum]; omega
    have hbpos : (base.toUInt64 + (w + 1)).toUInt32 > 0 := by
      rw [GT.gt, UInt32.lt_iff_toNat_lt, hb32]; simp
    simp only [ite_true]
    rw [ite_eq_right hsmall2, ite_eq_left hbpos, ite_eq_left (by
      rw [isValid_iff _ hr.inv, ofInt_toNat, hb32, hrel]; simp only [UInt32.reduceToNat]
      exact ⟨by omega, by omega⟩)]
    have hadd : (base + (w + 1).toUInt32).toNat = base.toNat + w.toNat + 1 := by
      rw [UInt32.toNat_add, h32]; omega
    have hbp : base + (w + 1).toUInt32 > 0 := by
      rw [GT.gt, UInt32.lt_iff_toNat_lt, hadd]; simp
    rw [ite_eq_left hbp]
    have e1 : (base + (w + 1).toUInt32 - 1 + 1).toNat = base.toNat + w.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hadd]; simp),
        hadd]; simp; omega
    have e2 : (m.insertCount - (base + (w + 1).toUInt32 - 1 + 1) + 1).toNat =
        s.inserts - (base.toNat + w.toNat + 1) + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e1]; omega),
        e1, hIC]; simp; omega
    rw [e2, hrel, ← hget]; congr 1; omega

/-- Every field-line reference Proxygen accepts names a live entry and returns it (§3.2.4-3.2.6),
except a relative reference with Base 0 (D3) or one whose index wraps past `2^32` (D4). The
Required Insert Count bound of §2.2.3 is not checked (D2): the conclusion holds with the insert
count in its place. -/
theorem fieldRef_sound (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s) (base : UInt32)
    (post : Bool) (w : UInt64) (h : Header) (hw : w.toNat ≤ 2 ^ 64 - 2)
    (hb : post = true ∨ 0 < base.toNat)
    (hwrap : post = false → w.toNat + 1 + s.inserts < 2 ^ 32 + base.toNat)
    (hm : Model.fieldRef m base post w = some h) :
    Spec.fieldRef s s.inserts base.toNat post w.toNat = some h := by
  have hL := len_lt m s hr
  have hlive := hr.live
  have hIC := hr.inserts
  have hICb := m.insertCount.toNat_lt
  have hu : Model.u32max.toNat = 2 ^ 32 - 1 := rfl
  have hrel := hr.entries
  have hB := base.toNat_lt
  have h1 := u64_succ w hw
  unfold Model.fieldRef Model.decoderIsValid Model.qIsValid Model.getDynamic at hm
  by_cases hsmall : w + 1 > Model.u32max
  · rw [ite_eq_left hsmall] at hm; cases hm
  rw [ite_eq_right hsmall] at hm
  have hsm : w.toNat + 1 ≤ 2 ^ 32 - 1 := by rw [GT.gt, UInt64.lt_iff_toNat_lt, h1, hu] at hsmall; omega
  have h32 : (w + 1).toUInt32.toNat = w.toNat + 1 := by rw [UInt64.toNat_toUInt32, h1]; omega
  unfold Spec.fieldRef Spec.entryAt
  cases post
  · have hBp : 0 < base.toNat := by simpa using hb
    have hBpos : base > 0 := by rw [GT.gt, UInt32.lt_iff_toNat_lt]; simpa using hBp
    have hwr := hwrap rfl
    simp only [Bool.false_eq_true, ite_false] at hm ⊢
    rw [ite_eq_left hBpos, ite_eq_left hBpos] at hm
    by_cases hv : Model.isValid m.tbl (UInt32.ofInt (↑(w + 1).toUInt32.toNat -
        (↑base.toNat - ↑m.insertCount.toNat))) = true
    · rw [ite_eq_left hv] at hm
      rw [isValid_iff _ hr.inv, ofInt_toNat, h32, hrel] at hv
      have hwB : w.toNat < base.toNat := by omega
      rw [ite_eq_left hwB]; dsimp only
      rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩]
      have e1 : (base - (w + 1).toUInt32).toNat = base.toNat - (w.toNat + 1) := by
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h32]; omega), h32]
      have e2 : (base - (w + 1).toUInt32 + 1).toNat = base.toNat - w.toNat := by
        rw [UInt32.toNat_add, e1]; simp; omega
      have e3 : (m.insertCount - (base - (w + 1).toUInt32 + 1) + 1).toNat =
          s.inserts - (base.toNat - w.toNat) + 1 := by
        rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e2]; omega),
          e2, hIC]; simp; omega
      rw [e3, hrel] at hm; rw [← hm]; congr 1; omega
    · rw [ite_eq_right hv] at hm; cases hm
  · have hsum : (base.toUInt64 + (w + 1)).toNat = base.toNat + w.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; simp; omega
    simp only [ite_true] at hm ⊢
    by_cases hs2 : base.toUInt64 + (w + 1) > Model.u32max
    · rw [ite_eq_left hs2] at hm; cases hm
    rw [ite_eq_right hs2] at hm
    have hsm2 : base.toNat + w.toNat + 1 ≤ 2 ^ 32 - 1 := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, hsum, hu] at hs2; omega
    have hb32 : (base.toUInt64 + (w + 1)).toUInt32.toNat = base.toNat + w.toNat + 1 := by
      rw [UInt64.toNat_toUInt32, hsum]; omega
    have hbpos : (base.toUInt64 + (w + 1)).toUInt32 > 0 := by
      rw [GT.gt, UInt32.lt_iff_toNat_lt, hb32]; simp
    rw [ite_eq_left hbpos] at hm
    by_cases hv : Model.isValid m.tbl (UInt32.ofInt (↑(1 : UInt32).toNat -
        (↑(base.toUInt64 + (w + 1)).toUInt32.toNat - ↑m.insertCount.toNat))) = true
    · rw [ite_eq_left hv] at hm
      rw [isValid_iff _ hr.inv, ofInt_toNat, hb32, hrel] at hv
      simp only [UInt32.reduceToNat] at hv
      obtain ⟨hv1, hv2⟩ := hv
      rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩]
      have hadd : (base + (w + 1).toUInt32).toNat = base.toNat + w.toNat + 1 := by
        rw [UInt32.toNat_add, h32]; omega
      have hbp : base + (w + 1).toUInt32 > 0 := by
        rw [GT.gt, UInt32.lt_iff_toNat_lt, hadd]; simp
      rw [ite_eq_left hbp] at hm
      have e1 : (base + (w + 1).toUInt32 - 1 + 1).toNat = base.toNat + w.toNat + 1 := by
        rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hadd]; simp),
          hadd]; simp; omega
      have e2 : (m.insertCount - (base + (w + 1).toUInt32 - 1 + 1) + 1).toNat =
          s.inserts - (base.toNat + w.toNat + 1) + 1 := by
        rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e1]; omega),
          e1, hIC]; simp; omega
      rw [e2, hrel] at hm; rw [← hm]; congr 1; omega
    · rw [ite_eq_right hv] at hm; cases hm

end ProxygenH3
