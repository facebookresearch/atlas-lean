/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.Frame

/-!
# Properties of the frame-layer specification

Universally quantified facts about `Spec.parseHeader`, `Spec.windowSizeOf`,
`Spec.walkBlocks` and `Spec.frameLength`: the header size bounds of §3.1.1.1 (2 to 14 header
bytes after the 4-byte magic, so at most 18), the `Window_Size` range of §3.1.1.1.2, and that a
frame boundary lies inside the input.

Proof style: `omega` is applied to atomic goals only (on a conjunction it pulls in
`Classical.choice`).
-/

namespace Rfc8878Zstd.Spec

theorem fcsFieldSize_le (f : Nat) (s : Bool) : fcsFieldSize f s ≤ 8 := by
  unfold fcsFieldSize
  split
  · cases s <;> decide
  all_goals decide

theorem fcsFieldSize_pos (f : Nat) : 1 ≤ fcsFieldSize f true := by
  unfold fcsFieldSize
  split <;> decide

theorem didFieldSize_le (f : Nat) : didFieldSize f ≤ 4 := by
  unfold didFieldSize
  split <;> decide

/-- §3.1.1.1: `Frame_Header` is at least 2 bytes. -/
theorem headerFieldsLength_ge (d : Descriptor) : 2 ≤ headerFieldsLength d := by
  unfold headerFieldsLength
  cases hs : d.singleSegment
  · simp only [Bool.false_eq_true, iteF (show ¬False from id)]
    omega
  · have := fcsFieldSize_pos d.fcsFlag
    simp only [iteT (show True from trivial)]
    omega

/-- §3.1.1.1: `Frame_Header` is at most 14 bytes. -/
theorem headerFieldsLength_le (d : Descriptor) : headerFieldsLength d ≤ 14 := by
  unfold headerFieldsLength
  have h2 := didFieldSize_le d.dictIdFlag
  cases hs : d.singleSegment
  · have h1 := fcsFieldSize_le d.fcsFlag false
    simp only [Bool.false_eq_true, iteF (show ¬False from id)]
    omega
  · have h1 := fcsFieldSize_le d.fcsFlag true
    simp only [iteT (show True from trivial)]
    omega

/-- What a successful `parseHeader` establishes. -/
theorem parseHeader_ok {b : Bytes} {h : Header} (hp : parseHeader b = .ok h) :
    5 ≤ b.length ∧ le b 0 4 = zstdMagic ∧
    4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4)) ≤ b.length ∧
    (Descriptor.ofByte (byteAt b 4)).reservedBit = false ∧ h = headerOf b := by
  unfold parseHeader at hp
  by_cases h1 : b.length < 5
  · rw [iteT h1] at hp; cases hp
  rw [iteF h1] at hp
  by_cases h2 : le b 0 4 ≠ zstdMagic
  · rw [iteT h2] at hp; cases hp
  rw [iteF h2] at hp
  by_cases h3 : b.length < 4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4))
  · rw [iteT h3] at hp; cases hp
  rw [iteF h3] at hp
  by_cases h4 : (Descriptor.ofByte (byteAt b 4)).reservedBit = true
  · rw [iteT h4] at hp; cases hp
  rw [iteF h4] at hp
  cases hp
  exact ⟨Nat.le_of_not_lt h1, Decidable.of_not_not h2, Nat.le_of_not_lt h3,
    Bool.eq_false_iff.mpr h4, rfl⟩

/-- The converse: the four checks are all `parseHeader` makes. -/
theorem parseHeader_of {b : Bytes} (h1 : 5 ≤ b.length) (h2 : le b 0 4 = zstdMagic)
    (h3 : 4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4)) ≤ b.length)
    (h4 : (Descriptor.ofByte (byteAt b 4)).reservedBit = false) :
    parseHeader b = .ok (headerOf b) := by
  unfold parseHeader
  rw [iteF (Nat.not_lt.mpr h1), iteF (fun h => h h2), iteF (Nat.not_lt.mpr h3),
    iteF (by rw [h4]; exact Bool.false_ne_true)]

/-- A parsed header, magic included, spans 6 to 18 bytes of the input. -/
theorem parseHeader_length {b : Bytes} {h : Header} (hp : parseHeader b = .ok h) :
    6 ≤ h.length ∧ h.length ≤ 18 ∧ h.length ≤ b.length := by
  obtain ⟨_, _, h3, _, rfl⟩ := parseHeader_ok hp
  have l1 := headerFieldsLength_ge (Descriptor.ofByte (byteAt b 4))
  have l2 := headerFieldsLength_le (Descriptor.ofByte (byteAt b 4))
  refine ⟨?_, ?_, ?_⟩
  · show 6 ≤ 4 + headerFieldsLength _; omega
  · show 4 + headerFieldsLength _ ≤ 18; omega
  · exact h3

/-- A parsed header never has the reserved bit set (§3.1.1.1.1.4). -/
theorem parseHeader_reserved {b : Bytes} {h : Header} (hp : parseHeader b = .ok h) :
    h.desc.reservedBit = false := by
  obtain ⟨_, _, _, h4, rfl⟩ := parseHeader_ok hp
  exact h4

/-- §3.1.1.1.2: "The minimum Window_Size is 1 KB." -/
theorem windowSizeOf_ge (wd : Nat) : 1024 ≤ windowSizeOf wd := by
  unfold windowSizeOf
  have hb1 : 2 ^ 10 ≤ 2 ^ (10 + wd / 8) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have : (2 : Nat) ^ 10 = 1024 := by decide
  simp only
  omega

/-- §3.1.1.1.2: "The maximum Window_Size is (1<<41) + 7*(1<<38) bytes". -/
theorem windowSizeOf_le (wd : Nat) (hwd : wd < 256) :
    windowSizeOf wd ≤ 2 ^ 41 + 7 * 2 ^ 38 := by
  unfold windowSizeOf
  simp only
  have he : wd / 8 ≤ 31 := by omega
  have hm : wd % 8 ≤ 7 := by omega
  have hb2 : 2 ^ (10 + wd / 8) ≤ 2 ^ 41 := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : 2 ^ (10 + wd / 8) / 8 ≤ 2 ^ 38 := by
    have : (2 : Nat) ^ 41 / 8 = 2 ^ 38 := by decide
    rw [← this]; exact Nat.div_le_div_right hb2
  have hadd : 2 ^ (10 + wd / 8) / 8 * (wd % 8) ≤ 2 ^ 38 * 7 := Nat.mul_le_mul hd hm
  omega

/-- The walk ends past its first block header and inside the input. -/
theorem walkBlocks_bounds (b : Bytes) (limit : Option Nat) (pos : Nat) :
    ∀ e hs, walkBlocks b limit pos = .ok (e, hs) → pos + 3 ≤ e ∧ e ≤ b.length := by
  fun_induction walkBlocks b limit pos <;> intro e hs hw
  · cases hw
  · cases hw
  · cases hw
  · cases hw
  · rename_i x hlen bh htype hlim next hnext hlast
    cases hw
    simp only [next] at hnext ⊢
    exact ⟨Nat.le_add_right _ _, Nat.le_of_not_lt hnext⟩
  · rename_i x hlen bh htype hlim next hnext hlast e2 hs2 hrec ih
    cases hw
    have := ih _ _ hrec
    simp only [next] at this
    refine ⟨?_, this.2⟩
    have := this.1
    omega
  · cases hw

/-- A walk that respects a block-size limit also succeeds, identically, without it. -/
theorem walkBlocks_limit (b : Bytes) (m : Nat) (pos : Nat) :
    ∀ r, walkBlocks b (some m) pos = .ok r → walkBlocks b none pos = .ok r := by
  fun_induction walkBlocks b (some m) pos <;> intro r hw
  · cases hw
  · cases hw
  · cases hw
  · cases hw
  · rename_i x hlen bh htype hlim next hnext hlast
    cases hw
    rw [walkBlocks, iteF hlen]
    simp only
    rw [iteF htype]
    simp only [Bool.false_eq_true, iteF (show ¬False from id)]
    rw [iteF hnext, iteT hlast]
  · rename_i x hlen bh htype hlim next hnext hlast e2 hs2 hrec ih
    cases hw
    rw [walkBlocks, iteF hlen]
    simp only
    rw [iteF htype]
    simp only [Bool.false_eq_true, iteF (show ¬False from id)]
    rw [iteF hnext, iteF hlast, ih _ hrec]
  · cases hw

theorem guard_le {α : Type} (len t n : Nat) (e : α)
    (h : (if len < t then (.error e : Except α Nat) else .ok t) = .ok n) : n ≤ len := by
  by_cases h1 : len < t
  · rw [iteT h1] at h; cases h
  · rw [iteF h1] at h; cases h; exact Nat.le_of_not_lt h1

/-- A frame never ends past the input. -/
theorem frameLength_le (b : Bytes) (e : Bool) (n : Nat) (h : frameLength b e = .ok n) :
    n ≤ b.length := by
  unfold frameLength at h
  split at h
  · unfold skippableFrameLength at h
    by_cases h1 : b.length < 8
    · rw [iteT h1] at h; cases h
    rw [iteF h1] at h
    exact guard_le _ _ _ _ h
  · unfold zstdFrameLength at h
    split at h
    · cases h
    split at h
    · cases h
    exact guard_le _ _ _ _ h

end Rfc8878Zstd.Spec
