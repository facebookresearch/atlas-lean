/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Relation.Libzstd.Frame

/-!
# Relation: libzstd's frame-header fields

Callers of `ZSTD_getFrameHeader` read its fields, not only its success.

* `getFrameHeader_fields`: on every header the specification parses whose window exponent is
  at most 21, the call succeeds, and the content size (`zstdContentSizeUnknown` when the
  header has none), the window size, the dictionary ID, the checksum flag and the header length
  are the specification's.
* `getFrameHeader_window_error`: a window exponent above 21 is an error.
* `getFrameHeader_ok_parse`: conversely, a successful parse that is not a skippable frame means
  the specification parses the header, with a window exponent of at most 21.
* `getFrameContentSize_spec`: the same for `ZSTD_getFrameContentSize`.
* The content size is reported as a raw 64-bit value, and libzstd's sentinels sit at the top of
  that range. `ZSTD_getFrameContentSize` returns sizes and sentinels in one value:
  `getFrameContentSize_known` says a declared size below `2^64 - 2` comes back as itself and is
  neither sentinel, while `contentSize_collides_error` and `contentSize_collides_unknown` show
  the two headers that declare `2^64 - 2` and `2^64 - 1`, which the specification parses, coming
  back as `ZSTD_CONTENTSIZE_ERROR` and `ZSTD_CONTENTSIZE_UNKNOWN`. `ZSTD_getFrameHeader` reports
  errors through its separate status instead and succeeds on both headers with the raw value
  (`getFrameHeader_fields`); there only the declared size `2^64 - 1` is ambiguous, since it is
  the `zstdContentSizeUnknown` reported for a header that declares no size.
-/

namespace Rfc8878Zstd.Relation.Libzstd

open Rfc8878Zstd Rfc8878Zstd.Spec Rfc8878Zstd.Libzstd

/-- The 1-octet little-endian read is the octet. -/
theorem le_one (b : Bytes) (p : Nat) : le b p 1 = byteAt b p := by
  show byteAt b p + 256 * 0 = byteAt b p
  rw [Nat.mul_zero, Nat.add_zero]

/-- The spec's field-size tables are libzstd's (for the dictionary ID, the same table; for
the content size, `zstdFcsFieldSize` with the single-segment 1-octet case added). -/
theorem did_eq (i : Nat) : zstdDidFieldSize i = didFieldSize i := by
  unfold zstdDidFieldSize didFieldSize
  rfl

/-- Closes one descriptor case of libzstd's content-size `switch` against the specification's
field, after the single-segment bit and the content-size flag have been rewritten to numerals. -/
local syntax (name := fcsCase) "fcs_case" : tactic
local macro_rules
  | `(tactic| fcs_case) => `(tactic| first
    | (rw [iteF (show ¬ (0 : Nat) = 1 by decide),
          iteT (show fcsFieldSize 0 (decide ((0 : Nat) = 1)) = 0 from rfl), Option.getD_none])
    | (rw [show fcsFieldSize 1 (decide ((0 : Nat) = 1)) = 2 from rfl,
          show (if decide ((0 : Nat) = 1) = true then 5 else 6) = 6 from rfl,
          iteF (show ¬ (2 : Nat) = 0 by decide), iteT (show (2 : Nat) = 2 from rfl),
          Option.getD_some, show 5 + (1 - 0) = 6 from rfl])
    | (rw [show fcsFieldSize 2 (decide ((0 : Nat) = 1)) = 4 from rfl,
          show (if decide ((0 : Nat) = 1) = true then 5 else 6) = 6 from rfl,
          iteF (show ¬ (4 : Nat) = 0 by decide), iteF (show ¬ (4 : Nat) = 2 by decide),
          Option.getD_some, show 5 + (1 - 0) = 6 from rfl, Nat.add_zero])
    | (rw [show fcsFieldSize 3 (decide ((0 : Nat) = 1)) = 8 from rfl,
          show (if decide ((0 : Nat) = 1) = true then 5 else 6) = 6 from rfl,
          iteF (show ¬ (8 : Nat) = 0 by decide), iteF (show ¬ (8 : Nat) = 2 by decide),
          Option.getD_some, show 5 + (1 - 0) = 6 from rfl, Nat.add_zero])
    | (rw [iteT trivial,
          show fcsFieldSize 0 (decide True) = 1 from rfl,
          show (if decide True = true then 5 else 6) = 5 from rfl,
          iteF (show ¬ (1 : Nat) = 0 by decide), iteF (show ¬ (1 : Nat) = 2 by decide),
          Option.getD_some, show 5 + (1 - 1) = 5 from rfl, Nat.add_zero, le_one])
    | (rw [show fcsFieldSize 1 (decide True) = 2 from rfl,
          show (if decide True = true then 5 else 6) = 5 from rfl,
          iteF (show ¬ (2 : Nat) = 0 by decide), iteT (show (2 : Nat) = 2 from rfl),
          Option.getD_some, show 5 + (1 - 1) = 5 from rfl])
    | (rw [show fcsFieldSize 2 (decide True) = 4 from rfl,
          show (if decide True = true then 5 else 6) = 5 from rfl,
          iteF (show ¬ (4 : Nat) = 0 by decide), iteF (show ¬ (4 : Nat) = 2 by decide),
          Option.getD_some, show 5 + (1 - 1) = 5 from rfl, Nat.add_zero])
    | (rw [show fcsFieldSize 3 (decide True) = 8 from rfl,
          show (if decide True = true then 5 else 6) = 5 from rfl,
          iteF (show ¬ (8 : Nat) = 0 by decide), iteF (show ¬ (8 : Nat) = 2 by decide),
          Option.getD_some, show 5 + (1 - 1) = 5 from rfl, Nat.add_zero]))

/-- What libzstd's parse yields for a header the specification parses, when the window
exponent of a non-single-segment frame is at most 21. -/
theorem getFrameHeader_fields (b : Bytes) {h : Header} (hp : parseHeader b = .ok h)
    (hw : ∀ wd, h.windowDescriptor = some wd → wd / 8 ≤ 21) :
    ∃ zfh, getFrameHeader b = .ok zfh ∧ zfh.skippable = false ∧
      zfh.frameContentSize = h.contentSize.getD zstdContentSizeUnknown ∧
      zfh.windowSize = h.windowSize ∧ zfh.dictID = h.dictionaryId ∧
      zfh.checksumFlag = h.desc.checksum ∧ zfh.headerSize = h.length := by
  obtain ⟨h5, hmag, hlen, hres, rfl⟩ := parseHeader_ok hp
  have hd := byteAt_lt b 4
  generalize hdd : byteAt b 4 = d at hd hlen hres
  have hres' : d / 8 % 2 = 0 := by
    have : ¬ d / 2 ^ 3 % 2 = 1 := fun h' => by
      have : (Descriptor.ofByte d).reservedBit = true := decide_eq_true h'
      rw [hres] at this; exact Bool.false_ne_true this
    omega
  have hfh : frameHeaderSize b = 4 + headerFieldsLength (Descriptor.ofByte d) := by
    unfold frameHeaderSize
    rw [show minInputSize - 1 = 4 from rfl, hdd]
    exact frameHeaderSizeOf_eq d hd
  have hssd : (Descriptor.ofByte d).singleSegment = decide (d / 32 % 2 = 1) := rfl
  have hw' : d / 32 % 2 = 0 → byteAt b 5 / 8 ≤ 21 := by
    intro h0
    apply hw
    show (if (Descriptor.ofByte (byteAt b 4)).singleSegment then none else some (byteAt b 5)) = _
    rw [hdd, hssd, decide_eq_false (by omega : ¬ d / 32 % 2 = 1)]
    rfl
  unfold getFrameHeader
  dsimp only
  rw [show minInputSize = 5 from rfl, show (5 : Nat) - 1 = 4 from rfl,
    show zstdMagicNumber = zstdMagic from rfl, hfh, hdd]
  rw [iteF (show ¬ b.length < 5 by omega), iteF (show ¬ le b 0 4 ≠ zstdMagic from fun h => h hmag),
    iteF (show ¬ b.length < 4 + headerFieldsLength (Descriptor.ofByte d) by omega),
    iteF (show ¬ d / 8 % 2 ≠ 0 by omega)]
  rw [iteF (show ¬ (d / 32 % 2 = 0 ∧ byteAt b 5 / 8 + zstdWindowLogAbsoluteMin >
      zstdWindowLogMax) from fun ⟨h1, h2⟩ => by
        have := hw' h1; unfold zstdWindowLogAbsoluteMin zstdWindowLogMax at h2; omega)]
  have hss : d / 32 % 2 = 0 ∨ d / 32 % 2 = 1 := by omega
  have hfs : d / 64 = 0 ∨ d / 64 = 1 ∨ d / 64 = 2 ∨ d / 64 = 3 := by omega
  have hm4 : d / 64 % 4 = d / 64 := Nat.mod_eq_of_lt (by omega)
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    unfold headerOf Descriptor.ofByte bit
    dsimp only
    rw [hdd, show (2 : Nat) ^ 5 = 32 from rfl, hm4, did_eq]
    rcases hss with hs | hs <;> rcases hfs with hf | hf | hf | hf <;> simp only [hs, hf] <;> fcs_case
  · dsimp only
    unfold Header.windowSize headerOf Descriptor.ofByte bit
    dsimp only
    rw [hdd, show (2 : Nat) ^ 5 = 32 from rfl, hm4, did_eq]
    rcases hss with hs | hs
    · simp only [hs]
      rw [iteT trivial,
        show (if decide ((0 : Nat) = 1) = true then none else some (byteAt b 5)) = some (byteAt b 5)
          from rfl]
      show _ = windowSizeOf (byteAt b 5)
      unfold windowSizeOf zstdWindowLogAbsoluteMin
      rw [Nat.add_comm (byteAt b 5 / 8) 10, iteF (show ¬ (0 : Nat) = 1 by decide)]
    · rcases hfs with hf | hf | hf | hf <;> simp only [hs, hf] <;>
        rw [show (if decide True = true then (none : Option Nat) else some (byteAt b 5)) = none
          from rfl] <;> rw [iteT trivial] <;> dsimp only <;> fcs_case
  · dsimp only
    unfold headerOf Descriptor.ofByte bit
    dsimp only
    rw [hdd, show (2 : Nat) ^ 5 = 32 from rfl, did_eq]
    rcases hss with hs | hs <;> rw [hs]
    · rw [iteF (show ¬ decide ((0 : Nat) = 1) = true by decide)]
    · rw [iteT (show decide ((1 : Nat) = 1) = true by decide)]
  · dsimp only
    unfold headerOf Descriptor.ofByte bit
    dsimp only
    rw [hdd]
  · dsimp only
    unfold headerOf
    dsimp only
    rw [hdd]

/-- The converse direction: a successful, non-skippable libzstd parse means the specification
parses the header too, with a window exponent of at most 21. -/
theorem getFrameHeader_ok_parse (b : Bytes) (fh : FrameHeader) (hg : getFrameHeader b = .ok fh)
    (hs : fh.skippable = false) :
    ∃ h, parseHeader b = .ok h ∧ ∀ wd, h.windowDescriptor = some wd → wd / 8 ≤ 21 := by
  unfold getFrameHeader at hg
  dsimp only at hg
  rw [show minInputSize = 5 from rfl, show (5 : Nat) - 1 = 4 from rfl,
    show zstdMagicNumber = zstdMagic from rfl] at hg
  by_cases h5 : b.length < 5
  · rw [iteT h5] at hg
    split at hg <;> cases hg
  rw [iteF h5] at hg
  by_cases hm : le b 0 4 ≠ zstdMagic
  · rw [iteT hm] at hg
    by_cases hk : isSkippable (le b 0 4) = true
    · rw [iteT hk] at hg
      by_cases h8 : b.length < zstdSkippableHeaderSize
      · rw [iteT h8] at hg; cases hg
      · rw [iteF h8] at hg; cases hg; exact Bool.noConfusion hs
    · rw [iteF hk] at hg; cases hg
  rw [iteF hm] at hg
  have hmag : le b 0 4 = zstdMagic := Decidable.of_not_not hm
  have hd := byteAt_lt b 4
  generalize hdd : byteAt b 4 = d at hg hd
  have hfh : frameHeaderSize b = 4 + headerFieldsLength (Descriptor.ofByte d) := by
    unfold frameHeaderSize
    rw [show minInputSize - 1 = 4 from rfl, hdd]
    exact frameHeaderSizeOf_eq d hd
  rw [hfh] at hg
  by_cases hf : b.length < 4 + headerFieldsLength (Descriptor.ofByte d)
  · rw [iteT hf] at hg; cases hg
  rw [iteF hf] at hg
  by_cases hr : d / 8 % 2 ≠ 0
  · rw [iteT hr] at hg; cases hg
  rw [iteF hr] at hg
  by_cases hw : d / 32 % 2 = 0 ∧ byteAt b 5 / 8 + zstdWindowLogAbsoluteMin > zstdWindowLogMax
  · rw [iteT hw] at hg; cases hg
  have hw' : d / 32 % 2 = 0 → byteAt b 5 / 8 ≤ 21 := fun h0 => by
    have : ¬ byteAt b 5 / 8 + zstdWindowLogAbsoluteMin > zstdWindowLogMax :=
      fun hl => hw ⟨h0, hl⟩
    unfold zstdWindowLogAbsoluteMin zstdWindowLogMax at this
    omega
  have hr' : d / 8 % 2 = 0 := Decidable.of_not_not hr
  clear hw hr hg hm
  have hres : (Descriptor.ofByte (byteAt b 4)).reservedBit = false := by
    rw [hdd]; exact decide_eq_false (by show ¬ d / 8 % 2 = 1; omega)
  refine ⟨headerOf b, parseHeader_of (by omega) hmag (by rw [hdd]; omega) hres, ?_⟩
  intro wd hwd
  have hss : (Descriptor.ofByte d).singleSegment = decide (d / 32 % 2 = 1) := rfl
  have hwd' : (if (Descriptor.ofByte (byteAt b 4)).singleSegment then none
      else some (byteAt b 5)) = some wd := hwd
  rw [hdd, hss] at hwd'
  by_cases hs1 : d / 32 % 2 = 1
  · rw [decide_eq_true hs1, iteT rfl] at hwd'; cases hwd'
  · rw [decide_eq_false hs1, iteF (by decide)] at hwd'
    cases hwd'
    exact hw' (by omega)

/-- A window exponent above 21 is an error for libzstd. -/
theorem getFrameHeader_window_error (b : Bytes) {h : Header} (hp : parseHeader b = .ok h)
    (wd : Nat) (hwd : h.windowDescriptor = some wd) (hbig : 21 < wd / 8) :
    getFrameHeader b = .err .frameParameter_windowTooLarge := by
  obtain ⟨h5, hmag, hlen, hres, rfl⟩ := parseHeader_ok hp
  have hd := byteAt_lt b 4
  generalize hdd : byteAt b 4 = d at hd hlen hres
  have hss : (Descriptor.ofByte d).singleSegment = decide (d / 32 % 2 = 1) := rfl
  have hwd' : (if (Descriptor.ofByte (byteAt b 4)).singleSegment then none
      else some (byteAt b 5)) = some wd := hwd
  rw [hdd, hss] at hwd'
  have hs0 : d / 32 % 2 = 0 := by
    by_cases hs1 : d / 32 % 2 = 1
    · rw [decide_eq_true hs1, iteT rfl] at hwd'; cases hwd'
    · omega
  rw [decide_eq_false (by omega : ¬ d / 32 % 2 = 1), iteF (by decide)] at hwd'
  cases hwd'
  have hres' : d / 8 % 2 = 0 := by
    have : ¬ d / 2 ^ 3 % 2 = 1 := fun h' => by
      have : (Descriptor.ofByte d).reservedBit = true := decide_eq_true h'
      rw [hres] at this; exact Bool.false_ne_true this
    omega
  have hfh : frameHeaderSize b = 4 + headerFieldsLength (Descriptor.ofByte d) := by
    unfold frameHeaderSize
    rw [show minInputSize - 1 = 4 from rfl, hdd]
    exact frameHeaderSizeOf_eq d hd
  unfold getFrameHeader
  dsimp only
  rw [show minInputSize = 5 from rfl, show (5 : Nat) - 1 = 4 from rfl,
    show zstdMagicNumber = zstdMagic from rfl, hfh, hdd]
  rw [iteF (show ¬ b.length < 5 by omega), iteF (show ¬ le b 0 4 ≠ zstdMagic from fun h => h hmag),
    iteF (show ¬ b.length < 4 + headerFieldsLength (Descriptor.ofByte d) by omega),
    iteF (show ¬ d / 8 % 2 ≠ 0 by omega)]
  rw [iteT (show d / 32 % 2 = 0 ∧ byteAt b 5 / 8 + zstdWindowLogAbsoluteMin >
      zstdWindowLogMax from ⟨hs0, by unfold zstdWindowLogAbsoluteMin zstdWindowLogMax; omega⟩)]

/-- `ZSTD_getFrameContentSize` on a header the specification parses (window exponent within
libzstd's range): the declared content size, or `zstdContentSizeUnknown` when absent. -/
theorem getFrameContentSize_spec (b : Bytes) {h : Header} (hp : parseHeader b = .ok h)
    (hw : ∀ wd, h.windowDescriptor = some wd → wd / 8 ≤ 21) :
    getFrameContentSize b = h.contentSize.getD zstdContentSizeUnknown := by
  obtain ⟨zfh, hg, hsk, hfcs, _⟩ := getFrameHeader_fields b hp hw
  unfold getFrameContentSize
  rw [hg]
  dsimp only
  rw [hsk, iteF (by decide), hfcs]

/-- A declared content size below `2^64 - 2` is returned as itself, and a caller can tell it from
both sentinels. -/
theorem getFrameContentSize_known (b : Bytes) {h : Header} (hp : parseHeader b = .ok h)
    (hw : ∀ wd, h.windowDescriptor = some wd → wd / 8 ≤ 21) {n : Nat}
    (hn : h.contentSize = some n) (hlt : n < zstdContentSizeError) :
    getFrameContentSize b = n ∧ getFrameContentSize b ≠ zstdContentSizeError ∧
      getFrameContentSize b ≠ zstdContentSizeUnknown := by
  rw [getFrameContentSize_spec b hp hw, hn, Option.getD_some]
  have h2 : zstdContentSizeError < zstdContentSizeUnknown := by decide
  exact ⟨rfl, Nat.ne_of_lt hlt, Nat.ne_of_lt (Nat.lt_trans hlt h2)⟩

/-- A single-segment header with an 8-byte `Frame_Content_Size` of `2^64 - 2`. -/
def fcsMinusTwo : Bytes := [0x28, 0xB5, 0x2F, 0xFD, 0xE0, 0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]

/-- The same header with `Frame_Content_Size` `2^64 - 1`. -/
def fcsMinusOne : Bytes := [0x28, 0xB5, 0x2F, 0xFD, 0xE0, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]

/-- The specification parses a declared content size of `2^64 - 2`, and `ZSTD_getFrameContentSize`
returns `ZSTD_CONTENTSIZE_ERROR` for it. (`ZSTD_getFrameHeader` succeeds on this header with the
raw value, by `getFrameHeader_fields`.) -/
theorem contentSize_collides_error :
    (parseHeader fcsMinusTwo).toOption.map Header.contentSize = some (some (2 ^ 64 - 2)) ∧
      getFrameContentSize fcsMinusTwo = zstdContentSizeError := by
  decide +kernel

/-- The specification parses a declared content size of `2^64 - 1`, and `ZSTD_getFrameContentSize`
returns `ZSTD_CONTENTSIZE_UNKNOWN`, the value it also returns when no size is declared. -/
theorem contentSize_collides_unknown :
    (parseHeader fcsMinusOne).toOption.map Header.contentSize = some (some (2 ^ 64 - 1)) ∧
      getFrameContentSize fcsMinusOne = zstdContentSizeUnknown := by
  decide +kernel

end Rfc8878Zstd.Relation.Libzstd
