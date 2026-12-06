/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.FrameProps

/-!
# Properties of the frame-header specification for callers that read the header

* `parseHeader_take`: the header parse reads only the first 18 octets, so it is unchanged when
  the buffer is cut to 18 or more octets (§3.1.1.1: with the magic, a header spans at most
  18 octets).
* `windowSizeOf_exponent_le`: a window of at most `2^m` octets with `m ≤ 31` has exponent at
  most 21 (§3.1.1.1.2), the largest a 64-bit libzstd decoder accepts.
-/

namespace Rfc8878Zstd.Spec

theorem headerOf_take (b : Bytes) (n : Nat) (hn : 18 ≤ n) : headerOf (b.take n) = headerOf b := by
  have h4 : byteAt (b.take n) 4 = byteAt b 4 := byteAt_take' b n 4 (by omega)
  have h5 : byteAt (b.take n) 5 = byteAt b 5 := byteAt_take' b n 5 (by omega)
  unfold headerOf
  dsimp only
  rw [h4, h5]
  have hdid := didFieldSize_le (Descriptor.ofByte (byteAt b 4)).dictIdFlag
  have hfcs := fcsFieldSize_le (Descriptor.ofByte (byteAt b 4)).fcsFlag
    (Descriptor.ofByte (byteAt b 4)).singleSegment
  have hpos : (if (Descriptor.ofByte (byteAt b 4)).singleSegment then 5 else 6) ≤ 6 := by
    split <;> omega
  rw [le_take b n _ _ (by omega), le_take b n _ _ (by omega)]

/-- The header parse is unchanged when the buffer is cut to 18 or more octets. -/
theorem parseHeader_take (b : Bytes) (n : Nat) (hn : 18 ≤ n) :
    parseHeader (b.take n) = parseHeader b := by
  have hl : (b.take n).length = min n b.length := List.length_take
  have hfl := headerFieldsLength_le (Descriptor.ofByte (byteAt b 4))
  have h4 : byteAt (b.take n) 4 = byteAt b 4 := byteAt_take' b n 4 (by omega)
  unfold parseHeader
  rw [hl, h4, le_take b n 0 4 (by omega), headerOf_take b n hn]
  by_cases h1 : b.length < 5
  · rw [iteT (show min n b.length < 5 by omega), iteT h1]
  rw [iteF (show ¬ min n b.length < 5 by omega), iteF h1]
  by_cases h3 : b.length < 4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4))
  · rw [iteT (show min n b.length < 4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4)) by
      omega), iteT h3]
  · rw [iteF (show ¬ min n b.length < 4 + headerFieldsLength (Descriptor.ofByte (byteAt b 4)) by
      omega), iteF h3]

/-- A window of at most `2^m` octets, `m ≤ 31`, has exponent at most 21. -/
theorem windowSizeOf_exponent_le (wd m : Nat) (hm : m ≤ 31) (hw : windowSizeOf wd ≤ 2 ^ m) :
    wd / 8 ≤ 21 := by
  by_cases hbig : wd / 8 ≤ 21
  · exact hbig
  have h1 : 2 ^ 32 ≤ 2 ^ (10 + wd / 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hm
  have h3 : 2 ^ (10 + wd / 8) ≤ windowSizeOf wd := by
    unfold windowSizeOf; simp only; omega
  have : (2 : Nat) ^ 31 < 2 ^ 32 := by decide
  omega

end Rfc8878Zstd.Spec
