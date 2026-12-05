/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.FrameProps
import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Model.Libzstd.Frame

/-!
# Relation: libzstd's frame-size walk against the specification

`findFrameCompressedSize_spec`: on every input that libzstd admits, `ZSTD_findFrameCompressedSize`
returns exactly the frame length of RFC 8878 §3.1 (without the `Block_Maximum_Size` check,
which the walk does not make). `findFrameCompressedSize_rejects_skippable` and
`findFrameCompressedSize_rejects_window`: on the inputs it does not admit, it returns an
error. Two policies separate the sets, both permitted by the RFC (§3.1.1.1.2 lets a decoder
reject a window beyond its range) or invisible below 4 GiB:

* a non-single-segment frame whose `Window_Descriptor` exponent exceeds 21
  (`windowLog > zstdWindowLogMax = 31`);
* a skippable frame whose `Frame_Size` is at least 2^32 - 8 (the `U32` sum
  `sizeU32 + zstdSkippableHeaderSize` wraps), which §3.1.2 allows up to 2^32 - 1.
-/

namespace Rfc8878Zstd.Relation.Libzstd

open Rfc8878Zstd Rfc8878Zstd.Spec Rfc8878Zstd.Libzstd

/-- The inputs libzstd's walk admits; see the module comment. -/
def admits (b : Bytes) : Prop :=
  (isSkippableMagic (le b 0 4) = true → le b 4 4 < 2 ^ 32 - 8) ∧
  (le b 0 4 = zstdMagic → (Descriptor.ofByte (byteAt b 4)).singleSegment = false →
    byteAt b 5 / 8 ≤ 21)

/-- The `U32` mask test and the specification's range test agree on 32-bit values. -/
theorem isSkippable_iff (x : Nat) (hx : x < 2 ^ 32) :
    Libzstd.isSkippable x = isSkippableMagic x := by
  unfold Libzstd.isSkippable isSkippableMagic zstdMagicSkippableStart
  by_cases h : x / 16 * 16 = 0x184D2A50
  · have h1 : 0x184D2A50 ≤ x := by omega
    have h2 : x ≤ 0x184D2A5F := by omega
    simp [h, h1, h2]
  · by_cases h1 : 0x184D2A50 ≤ x
    · have h2 : ¬ x ≤ 0x184D2A5F := by omega
      simp [h, h2]
    · simp [h, h1]

/-- `ZSTD_frameHeaderSize_internal` equals the specification's header length, for every
descriptor byte. -/
theorem frameHeaderSizeOf_eq : ∀ d, d < 256 →
    frameHeaderSizeOf d = 4 + headerFieldsLength (Descriptor.ofByte d) := by
  decide +kernel

theorem contentLength_rle (v : Nat) (h : v / 2 % 4 = 1) :
    (BlockHeader.ofNat v).contentLength = 1 := by
  show (if v / 2 % 4 = 1 then 1 else v / 8) = 1
  rw [iteT h]

theorem contentLength_other (v : Nat) (h : ¬ v / 2 % 4 = 1) :
    (BlockHeader.ofNat v).contentLength = v / 8 := by
  show (if v / 2 % 4 = 1 then 1 else v / 8) = v / 8
  rw [iteF h]

/-- One block step of libzstd's loop: the content length (`cBlockSize`) it uses is the
specification's `contentLength`. -/
theorem getcBlockSize_ok (b : Bytes) (x rem : Nat) (h3 : ¬ rem < 3)
    (htype : ¬ (BlockHeader.ofNat (le b x 3)).type = 3) :
    getcBlockSize b x rem =
      .ok ((BlockHeader.ofNat (le b x 3)).contentLength, (BlockHeader.ofNat (le b x 3)).last) := by
  unfold getcBlockSize zstdBlockHeaderSize
  rw [iteF h3]
  have ht : ¬ le b x 3 / 2 % 4 = 3 := htype
  by_cases h1 : le b x 3 / 2 % 4 = 1
  · show (if le b x 3 / 2 % 4 = 1 then _ else _) = _
    rw [iteT h1, contentLength_rle _ h1]
    rfl
  · show (if le b x 3 / 2 % 4 = 1 then _ else _) = _
    rw [iteF h1, iteF ht, contentLength_other _ h1]
    rfl

/-- The block loops agree: libzstd's `(ip, remaining)` loop with `remaining = srcSize - ip`
ends where the specification's walk ends, and fails where it fails. -/
theorem blockLoop_eq (b : Bytes) (ip : Nat) :
    ip ≤ b.length →
    (blockLoop b ip (b.length - ip)).toOption = (walkBlocks b none ip).toOption.map Prod.fst := by
  fun_induction walkBlocks b none ip <;> intro hip
  · rename_i x hlen
    rw [blockLoop, getcBlockSize]
    rw [iteT (show b.length - x < zstdBlockHeaderSize by unfold zstdBlockHeaderSize; omega)]
    rfl
  · rename_i x hlen bh htype
    rw [blockLoop, getcBlockSize]
    rw [iteF (show ¬ b.length - x < zstdBlockHeaderSize by unfold zstdBlockHeaderSize; omega)]
    simp only
    have ht : le b x 3 / 2 % 4 = 3 := htype
    rw [iteF (show ¬ le b x 3 / 2 % 4 = 1 by omega), iteT ht]
    rfl
  · rename_i x hlen bh htype hlim
    simp only [Bool.false_eq_true] at hlim
  · rename_i x hlen bh htype hlim next hnext
    rw [blockLoop, getcBlockSize_ok b x _ (by omega) htype]
    rw [show zstdBlockHeaderSize = 3 from rfl]
    dsimp only
    have hn : b.length < x + 3 + (BlockHeader.ofNat (le b x 3)).contentLength := hnext
    rw [iteT (show 3 + (BlockHeader.ofNat (le b x 3)).contentLength > b.length - x by omega)]
    rfl
  · rename_i x hlen bh htype hlim next hnext hlast
    rw [blockLoop, getcBlockSize_ok b x _ (by omega) htype]
    rw [show zstdBlockHeaderSize = 3 from rfl]
    dsimp only
    have hn : ¬ b.length < x + 3 + (BlockHeader.ofNat (le b x 3)).contentLength := hnext
    rw [iteF (show ¬ 3 + (BlockHeader.ofNat (le b x 3)).contentLength > b.length - x by omega),
      iteT hlast]
    rfl
  · rename_i x hlen bh htype hlim next hnext hlast e2 hs2 hrec ih
    rw [blockLoop, getcBlockSize_ok b x _ (by omega) htype]
    rw [show zstdBlockHeaderSize = 3 from rfl]
    dsimp only
    have hn : ¬ b.length < x + 3 + (BlockHeader.ofNat (le b x 3)).contentLength := hnext
    rw [iteF (show ¬ 3 + (BlockHeader.ofNat (le b x 3)).contentLength > b.length - x by omega),
      iteF hlast]
    have hr : b.length - x - (3 + (BlockHeader.ofNat (le b x 3)).contentLength) =
        b.length - (x + 3 + (BlockHeader.ofNat (le b x 3)).contentLength) := by omega
    rw [hr, ih (by omega), hrec]
    rfl
  · rename_i x hlen bh htype hlim next hnext hlast err hrec ih
    rw [blockLoop, getcBlockSize_ok b x _ (by omega) htype]
    rw [show zstdBlockHeaderSize = 3 from rfl]
    dsimp only
    have hn : ¬ b.length < x + 3 + (BlockHeader.ofNat (le b x 3)).contentLength := hnext
    rw [iteF (show ¬ 3 + (BlockHeader.ofNat (le b x 3)).contentLength > b.length - x by omega),
      iteF hlast]
    have hr : b.length - x - (3 + (BlockHeader.ofNat (le b x 3)).contentLength) =
        b.length - (x + 3 + (BlockHeader.ofNat (le b x 3)).contentLength) := by omega
    rw [hr, ih (by omega), hrec]

theorem ss_iff (d : Nat) : (Descriptor.ofByte d).singleSegment = true ↔ d / 32 % 2 = 1 := by
  show decide (d / 2 ^ 5 % 2 = 1) = true ↔ _
  exact decide_eq_true_iff

theorem res_iff (d : Nat) : (Descriptor.ofByte d).reservedBit = true ↔ d / 8 % 2 = 1 := by
  show decide (d / 2 ^ 3 % 2 = 1) = true ↔ _
  exact decide_eq_true_iff

theorem chk_eq (d : Nat) : (Descriptor.ofByte d).checksum = decide (d / 4 % 2 = 1) := rfl

/-- libzstd's header parse when every check passes. -/
theorem getFrameHeader_zstd (b : Bytes) (h5 : ¬ b.length < 5) (hmag : le b 0 4 = zstdMagic)
    (hfh : ¬ b.length < frameHeaderSize b) (hres : byteAt b 4 / 8 % 2 = 0)
    (hwin : byteAt b 4 / 32 % 2 = 0 → byteAt b 5 / 8 ≤ 21) :
    ∃ zfh, getFrameHeader b = .ok zfh ∧ zfh.headerSize = frameHeaderSize b ∧
      zfh.checksumFlag = decide (byteAt b 4 / 4 % 2 = 1) := by
  unfold getFrameHeader
  dsimp only
  rw [show minInputSize = 5 from rfl, show (5 : Nat) - 1 = 4 from rfl,
    show zstdMagicNumber = zstdMagic from rfl]
  rw [iteF h5, iteF (show ¬ le b 0 4 ≠ zstdMagic from fun h => h hmag), iteF hfh]
  rw [iteF (show ¬ byteAt b 4 / 8 % 2 ≠ 0 from fun h => h hres)]
  have hw : ¬ (byteAt b 4 / 32 % 2 = 0 ∧
      byteAt b 5 / 8 + zstdWindowLogAbsoluteMin > zstdWindowLogMax) := by
    intro ⟨h1, h2⟩
    have := hwin h1
    unfold zstdWindowLogAbsoluteMin zstdWindowLogMax at h2
    omega
  rw [iteF hw]
  exact ⟨_, rfl, rfl, rfl⟩

/-- libzstd's header parse fails (or asks for more bytes) on a non-skippable buffer that the
specification's `parseHeader` rejects for size, magic or reserved bit. -/
theorem getFrameHeader_not_ok (b : Bytes) (hsk : Libzstd.isSkippable (le b 0 4) = false)
    (hbad : b.length < 5 ∨ le b 0 4 ≠ zstdMagic ∨ b.length < frameHeaderSize b ∨
      byteAt b 4 / 8 % 2 = 1) :
    ∀ zfh, getFrameHeader b ≠ .ok zfh := by
  intro zfh hg
  unfold getFrameHeader at hg
  dsimp only at hg
  rw [show minInputSize = 5 from rfl, show (5 : Nat) - 1 = 4 from rfl,
    show zstdMagicNumber = zstdMagic from rfl] at hg
  by_cases h5 : b.length < 5
  · rw [iteT h5] at hg
    split at hg <;> cases hg
  rw [iteF h5] at hg
  by_cases hm : le b 0 4 ≠ zstdMagic
  · rw [iteT hm, hsk] at hg
    simp only [Bool.false_eq_true, iteF (show ¬False from id)] at hg
    cases hg
  rw [iteF hm] at hg
  have hm' : le b 0 4 = zstdMagic := Decidable.of_not_not hm
  by_cases hf : b.length < frameHeaderSize b
  · rw [iteT hf] at hg; cases hg
  rw [iteF hf] at hg
  have hr : byteAt b 4 / 8 % 2 = 1 := by
    rcases hbad with h | h | h | h
    · exact absurd h h5
    · exact absurd hm' h
    · exact absurd h hf
    · exact h
  rw [iteT (show byteAt b 4 / 8 % 2 ≠ 0 by omega)] at hg
  cases hg

theorem toOption_none_error {ε α : Type} {x : Except ε α} (h : x.toOption = none) :
    ∃ e, x = .error e := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => cases h

theorem toOption_some_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok a' => cases h; rfl

/-- A buffer that starts with a skippable magic but is shorter than 8 bytes never yields a
header. -/
theorem getFrameHeader_skippable_short (b : Bytes) (hsk : Libzstd.isSkippable (le b 0 4) = true)
    (h8 : b.length < 8) : ∀ zfh, getFrameHeader b ≠ .ok zfh := by
  intro zfh hg
  unfold getFrameHeader at hg
  dsimp only at hg
  by_cases h5 : b.length < minInputSize
  · rw [iteT h5] at hg
    split at hg <;> cases hg
  rw [iteF h5] at hg
  have hne : le b 0 4 ≠ zstdMagicNumber := by
    intro h
    rw [h] at hsk
    unfold Libzstd.isSkippable zstdMagicNumber zstdMagicSkippableStart at hsk
    cases hsk
  rw [iteT hne, iteT hsk, iteT (show b.length < zstdSkippableHeaderSize from h8)] at hg
  cases hg

theorem zstdFrameLength_none_of_parse {b : Bytes} {e : Bool}
    (hp : ∀ h, parseHeader b ≠ .ok h) : (zstdFrameLength b e).toOption = none := by
  unfold zstdFrameLength
  cases hq : parseHeader b with
  | error err => rfl
  | ok h => exact absurd hq (hp h)

/-- **libzstd's frame walk equals the specification on every admitted input.**
`ZSTD_findFrameCompressedSize` succeeds exactly when RFC 8878 §3.1 delimits a frame at offset
0 (skippable or Zstandard, block sizes unchecked), and returns its length. -/
theorem findFrameCompressedSize_spec (b : Bytes) (ha : admits b) :
    (findFrameCompressedSize b).toOption = (frameLength b false).toOption := by
  have hm32 : le b 0 4 < 2 ^ 32 := by
    have := le_lt b 0 4
    have e : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    rw [e] at this; exact this
  have hiff := isSkippable_iff (le b 0 4) hm32
  have hd := byteAt_lt b 4
  unfold findFrameCompressedSize frameLength
  by_cases hsk : isSkippableMagic (le b 0 4) = true
  · have hlib : Libzstd.isSkippable (le b 0 4) = true := by rw [hiff]; exact hsk
    by_cases h8 : 8 ≤ b.length
    · rw [iteT (show b.length ≥ zstdSkippableHeaderSize ∧ Libzstd.isSkippable (le b 0 4) = true
          from ⟨h8, hlib⟩), iteT (show 4 ≤ b.length ∧ isSkippableMagic (le b 0 4) = true
          from ⟨by omega, hsk⟩)]
      unfold readSkippableFrameSize skippableFrameLength
      have hs := ha.1 hsk
      rw [iteF (show ¬ b.length < zstdSkippableHeaderSize by
        unfold zstdSkippableHeaderSize; omega),
        iteF (show ¬ b.length < 8 by omega)]
      dsimp only
      have hmod : (le b zstdFrameIdSize 4 + zstdSkippableHeaderSize) % 2 ^ 32 =
          le b 4 4 + 8 :=
        Nat.mod_eq_of_lt (by unfold zstdFrameIdSize zstdSkippableHeaderSize; omega)
      rw [iteF (show ¬ (le b zstdFrameIdSize 4 + zstdSkippableHeaderSize) % 2 ^ 32 <
          le b zstdFrameIdSize 4 by rw [hmod]; unfold zstdFrameIdSize; omega)]
      by_cases hl : b.length < 8 + le b 4 4
      · rw [iteT hl, iteT (show zstdSkippableHeaderSize + le b zstdFrameIdSize 4 > b.length by
          unfold zstdSkippableHeaderSize zstdFrameIdSize; omega)]
        rfl
      · rw [iteF hl, iteF (show ¬ zstdSkippableHeaderSize + le b zstdFrameIdSize 4 > b.length by
          unfold zstdSkippableHeaderSize zstdFrameIdSize; omega)]
        rfl
    · rw [iteF (show ¬ (b.length ≥ zstdSkippableHeaderSize ∧ Libzstd.isSkippable (le b 0 4) = true)
          from fun h => h8 h.1)]
      have hspec : (if 4 ≤ b.length ∧ isSkippableMagic (le b 0 4) = true then
          skippableFrameLength b else zstdFrameLength b false).toOption = none := by
        by_cases h4 : 4 ≤ b.length
        · rw [iteT (show 4 ≤ b.length ∧ isSkippableMagic (le b 0 4) = true from ⟨h4, hsk⟩)]
          unfold skippableFrameLength
          rw [iteT (show b.length < 8 by omega)]
          rfl
        · rw [iteF (show ¬ (4 ≤ b.length ∧ isSkippableMagic (le b 0 4) = true) from
            fun h => h4 h.1)]
          refine zstdFrameLength_none_of_parse ?_
          intro h hp
          have := (parseHeader_ok hp).1
          omega
      rw [hspec]
      have hno := getFrameHeader_skippable_short b hlib (by omega)
      cases hg : getFrameHeader b with
      | err e => rfl
      | needMore n => rfl
      | ok zfh => exact absurd hg (hno zfh)
  · have hlib : Libzstd.isSkippable (le b 0 4) = false := by
      rw [hiff]; exact Bool.eq_false_iff.mpr hsk
    rw [iteF (show ¬ (b.length ≥ zstdSkippableHeaderSize ∧ Libzstd.isSkippable (le b 0 4) = true)
        from fun h => by rw [hlib] at h; exact Bool.false_ne_true h.2),
      iteF (show ¬ (4 ≤ b.length ∧ isSkippableMagic (le b 0 4) = true) from fun h => hsk h.2)]
    have hfhs : frameHeaderSize b = 4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4)) :=
      frameHeaderSizeOf_eq _ hd
    by_cases hbad : b.length < 5 ∨ le b 0 4 ≠ zstdMagic ∨ b.length < frameHeaderSize b ∨
        byteAt b 4 / 8 % 2 = 1
    · have hspec : (zstdFrameLength b false).toOption = none := by
        refine zstdFrameLength_none_of_parse ?_
        intro h hp
        obtain ⟨p1, p2, p3, p4, -⟩ := parseHeader_ok hp
        have p4' : ¬ byteAt b 4 / 8 % 2 = 1 := fun h => by
          rw [(res_iff _).mpr h] at p4; exact Bool.false_ne_true p4.symm
        rcases hbad with h | h | h | h
        · omega
        · exact h p2
        · rw [hfhs] at h; omega
        · exact p4' h
      rw [hspec]
      have hno := getFrameHeader_not_ok b hlib hbad
      cases hg : getFrameHeader b with
      | err e => rfl
      | needMore n => rfl
      | ok zfh => exact absurd hg (hno zfh)
    · have h5 : ¬ b.length < 5 := fun h => hbad (Or.inl h)
      have hmag : le b 0 4 = zstdMagic := Decidable.of_not_not (fun h => hbad (Or.inr (Or.inl h)))
      have hfh : ¬ b.length < frameHeaderSize b := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
      have hres : byteAt b 4 / 8 % 2 = 0 := by
        have : ¬ byteAt b 4 / 8 % 2 = 1 := fun h => hbad (Or.inr (Or.inr (Or.inr h)))
        omega
      have hres' : (Descriptor.ofByte (byteAt b 4)).reservedBit = false := by
        cases hr : (Descriptor.ofByte (byteAt b 4)).reservedBit
        · rfl
        · have := (res_iff _).mp hr; omega
      have hwin : byteAt b 4 / 32 % 2 = 0 → byteAt b 5 / 8 ≤ 21 := by
        intro h0
        apply ha.2 hmag
        cases hs : (Descriptor.ofByte (byteAt b 4)).singleSegment
        · rfl
        · have := (ss_iff _).mp hs; omega
      obtain ⟨zfh, hz, hzs, hzc⟩ := getFrameHeader_zstd b h5 hmag hfh hres hwin
      rw [hz]
      dsimp only
      unfold zstdFrameLength
      rw [parseHeader_of (by omega) hmag (by rw [← hfhs]; omega) hres']
      dsimp only
      have hlen : (headerOf b).length = frameHeaderSize b := by rw [hfhs]; rfl
      have hle : zfh.headerSize ≤ b.length := by rw [hzs]; omega
      have hloop := blockLoop_eq b zfh.headerSize hle
      rw [hzs] at hloop
      rw [hzs, ← hlen]
      rw [← hlen] at hloop
      simp only [Bool.false_eq_true, iteF (show ¬False from id)]
      cases hw : walkBlocks b none (headerOf b).length with
      | error err =>
        rw [hw] at hloop
        obtain ⟨e', he'⟩ := toOption_none_error hloop
        rw [he']
        rfl
      | ok r =>
        obtain ⟨e, hs⟩ := r
        rw [hw] at hloop
        have hbl := toOption_some_ok hloop
        rw [hbl]
        dsimp only
        have he := (walkBlocks_bounds b none _ e hs hw).2
        have hck : (headerOf b).desc.checksum = zfh.checksumFlag := by rw [hzc]; rfl
        rw [hck]
        cases zfh.checksumFlag
        · simp only [Bool.false_eq_true, iteF (show ¬False from id)]
          rw [iteF (show ¬ b.length < e + 0 by omega)]
          rfl
        · simp only [iteT (show True from trivial)]
          by_cases h4 : b.length - e < 4
          · rw [iteT h4, iteT (show b.length < e + 4 by omega)]
            rfl
          · rw [iteF h4, iteF (show ¬ b.length < e + 4 by omega)]
            rfl

/-- Outside the admitted set, libzstd rejects: a skippable frame whose `Frame_Size + 8` wraps
a `U32`. §3.1.2 allows `Frame_Size` up to 2^32 - 1, so when the input holds all of it (4 GiB or
more) this rejects an RFC-valid frame. -/
theorem findFrameCompressedSize_rejects_skippable (b : Bytes)
    (hsk : isSkippableMagic (le b 0 4) = true) (hs : 2 ^ 32 - 8 ≤ le b 4 4) :
    (findFrameCompressedSize b).toOption = none := by
  have hm32 : le b 0 4 < 2 ^ 32 := by
    have := le_lt b 0 4
    have e : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    rw [e] at this; exact this
  have hlib : Libzstd.isSkippable (le b 0 4) = true := by
    rw [isSkippable_iff _ hm32]; exact hsk
  have h4 : le b 4 4 < 2 ^ 32 := by
    have := le_lt b 4 4
    have e : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    rw [e] at this; exact this
  unfold findFrameCompressedSize
  by_cases h8 : 8 ≤ b.length
  · rw [iteT (show b.length ≥ zstdSkippableHeaderSize ∧ Libzstd.isSkippable (le b 0 4) = true
        from ⟨h8, hlib⟩)]
    unfold readSkippableFrameSize
    rw [iteF (show ¬ b.length < zstdSkippableHeaderSize from Nat.not_lt.mpr h8)]
    dsimp only
    have hmod : (le b zstdFrameIdSize 4 + zstdSkippableHeaderSize) % 2 ^ 32 =
        le b 4 4 + 8 - 2 ^ 32 := by
      unfold zstdFrameIdSize zstdSkippableHeaderSize
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [iteT (show (le b zstdFrameIdSize 4 + zstdSkippableHeaderSize) % 2 ^ 32 <
        le b zstdFrameIdSize 4 by rw [hmod]; unfold zstdFrameIdSize; omega)]
    rfl
  · rw [iteF (show ¬ (b.length ≥ zstdSkippableHeaderSize ∧ Libzstd.isSkippable (le b 0 4) = true)
        from fun h => h8 h.1)]
    have hno := getFrameHeader_skippable_short b hlib (by omega)
    cases hg : getFrameHeader b with
    | err e => rfl
    | needMore n => rfl
    | ok zfh => exact absurd hg (hno zfh)

/-- **Divergence (large skippable frames).** A complete skippable frame whose `Frame_Size` is at
least `2^32 - 8` has the RFC length `8 + Frame_Size` (§3.1.2 allows any 32-bit size), and
libzstd rejects it. -/
theorem findFrameCompressedSize_diverges_skippable (b : Bytes)
    (hsk : isSkippableMagic (le b 0 4) = true) (hs : 2 ^ 32 - 8 ≤ le b 4 4)
    (hlen : 8 + le b 4 4 ≤ b.length) :
    (frameLength b false).toOption = some (8 + le b 4 4) ∧
      (findFrameCompressedSize b).toOption = none := by
  refine ⟨?_, findFrameCompressedSize_rejects_skippable b hsk hs⟩
  unfold frameLength
  rw [iteT (show 4 ≤ b.length ∧ isSkippableMagic (le b 0 4) = true from ⟨by omega, hsk⟩)]
  unfold skippableFrameLength
  rw [iteF (show ¬ b.length < 8 by omega)]
  dsimp only
  rw [iteF (show ¬ b.length < 8 + le b 4 4 by omega)]
  rfl

/-- Outside the admitted set, libzstd rejects: a non-single-segment frame whose window
exponent exceeds 21, i.e. `windowLog > zstdWindowLogMax` (§3.1.1.1.2 lets a decoder reject
windows beyond its range). -/
theorem findFrameCompressedSize_rejects_window (b : Bytes) (hmag : le b 0 4 = zstdMagic)
    (hss : (Descriptor.ofByte (byteAt b 4)).singleSegment = false) (hw : 21 < byteAt b 5 / 8) :
    (findFrameCompressedSize b).toOption = none := by
  have hnsk : Libzstd.isSkippable (le b 0 4) = false := by
    rw [hmag]; rfl
  unfold findFrameCompressedSize
  rw [iteF (show ¬ (b.length ≥ zstdSkippableHeaderSize ∧ Libzstd.isSkippable (le b 0 4) = true)
      from fun h => by rw [hnsk] at h; exact Bool.false_ne_true h.2)]
  have hno : ∀ zfh, getFrameHeader b ≠ .ok zfh := by
    by_cases hbad : b.length < 5 ∨ le b 0 4 ≠ zstdMagic ∨ b.length < frameHeaderSize b ∨
        byteAt b 4 / 8 % 2 = 1
    · exact getFrameHeader_not_ok b hnsk hbad
    · intro zfh hg
      have h5 : ¬ b.length < 5 := fun h => hbad (Or.inl h)
      have hfh : ¬ b.length < frameHeaderSize b := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
      have hres : ¬ byteAt b 4 / 8 % 2 ≠ 0 := by
        have : ¬ byteAt b 4 / 8 % 2 = 1 := fun h => hbad (Or.inr (Or.inr (Or.inr h)))
        omega
      have h32 : byteAt b 4 / 32 % 2 = 0 := by
        have : ¬ byteAt b 4 / 32 % 2 = 1 := fun h => by
          rw [(ss_iff _).mpr h] at hss; exact Bool.false_ne_true hss.symm
        omega
      unfold getFrameHeader at hg
      dsimp only at hg
      rw [show minInputSize = 5 from rfl, show (5 : Nat) - 1 = 4 from rfl,
        show zstdMagicNumber = zstdMagic from rfl] at hg
      rw [iteF h5, iteF (show ¬ le b 0 4 ≠ zstdMagic from fun h => h hmag), iteF hfh,
        iteF hres] at hg
      rw [iteT (show byteAt b 4 / 32 % 2 = 0 ∧
          byteAt b 5 / 8 + zstdWindowLogAbsoluteMin > zstdWindowLogMax by
        unfold zstdWindowLogAbsoluteMin zstdWindowLogMax; exact ⟨h32, by omega⟩)] at hg
      cases hg
  cases hg : getFrameHeader b with
  | err e => rfl
  | needMore n => rfl
  | ok zfh => exact absurd hg (hno zfh)

end Rfc8878Zstd.Relation.Libzstd
