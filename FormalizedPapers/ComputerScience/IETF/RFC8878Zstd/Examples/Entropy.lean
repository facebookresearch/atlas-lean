/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.Fse
import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.Huffman
import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Model.Libzstd.Huffman

/-!
# Entropy-table test vectors

* §4.2.1's worked example (Tables 23 and 24): weights 4, 3, 2, 0, 1 (and the implied 1) give
  `Number_of_Bits` 1, 2, 3, 0, 4, 4 with `Max_Number_of_Bits = 4`.
* A hand-assembled FSE description: accuracy log 5, probabilities 16 and 16. The first value
  (17 of 0 .. 33) takes the short 5-bit form; the second (17 of 0 .. 17) the long 5-bit form,
  code 31. Bits, little-endian: `0000 | 10001 | 11111`, bytes `0x10 0x3F`.
-/

namespace Rfc8878Zstd.Examples.Entropy

open Rfc8878Zstd Rfc8878Zstd.Spec

example : weightsToBits [4, 3, 2, 0, 1] = some (4, [1, 2, 3, 0, 4, 4]) := by decide
example :
    (Libzstd.readStatsWeights [4, 3, 2, 0, 1]).toOption = some (4, 6, [4, 3, 2, 0, 1, 1]) := by
  decide +kernel

/-- A two-symbol FSE description. -/
def twoSymbols : Bytes := [0x10, 0x3F]

example : decodeNCountWithin twoSymbols 255 9 =
    some { accuracyLog := 5, probs := [16, 16], bitsUsed := 14 } := by decide +kernel
/-- Under the exact reading the context's symbol count must match: two here, not 36. -/
example : decodeNCount twoSymbols 2 9 =
    some { accuracyLog := 5, probs := [16, 16], bitsUsed := 14 } := by decide +kernel
example : decodeNCount twoSymbols 36 9 = none := by decide +kernel
example : decodeNCount twoSymbols 256 9 = none := by decide +kernel
/-- An expected count above 256 is outside the domain. -/
example : decodeNCount twoSymbols 257 9 = none := by decide +kernel
/-- The accuracy log above the context's maximum is rejected. -/
example : decodeNCountWithin twoSymbols 255 4 = none := by decide +kernel

/-- `F0 03`: accuracy log 5 and the single probability 32 (value 33 in the long 6-bit form,
code 63). It totals `2^5`, but §4.1.1 requires two or more nonzero probabilities. -/
def oneSymbol : Bytes := [0xF0, 0x03]

example : decodeNCountRaw oneSymbol 255 9 =
    some { accuracyLog := 5, probs := [32], bitsUsed := 10 } := by decide +kernel
example : decodeNCountWithin oneSymbol 255 9 = none := by decide +kernel

/-- Probability 16, then 255 zeros through repeat flags, then 16: 257 symbols, two of them
nonzero. With a symbol bound of 256 the raw loop decodes all 257; the expected count "never
exceeds 256", so the description is rejected. -/
def wide : Bytes := [0x10, 0xE3] ++ List.replicate 20 0xFF ++ [0xDF, 0x0F]

example : (decodeNCountRaw wide 256 9).map (fun n => (n.probs.length, nonzeroCount n.probs)) =
    some (257, 2) := by decide +kernel
example : decodeNCountWithin wide 256 9 = none := by decide +kernel

end Rfc8878Zstd.Examples.Entropy
