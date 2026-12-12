/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityTwoPow

/-!
# Tests for dyadic Thue–Morse Quarto complexity

The exponents four and five exercise the complexity formula, its excess over Thue–Morse,
and the number of new factors. The second example also derives Thue–Morse complexity.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 31 (`jis-2026-26.4.1-thm-31`).
-/

namespace MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityTwoPow

open MetaMathlibExt

example : wordFactorComplexity thueMorseQuarto 16 = 50 ∧
    wordFactorComplexity thueMorseQuarto 16 = wordFactorComplexity thueMorse 16 + 4 ∧
    (InfiniteWord.factorSet thueMorseQuarto 16 \
      InfiniteWord.factorSet thueMorse 16).ncard = 4 := by
  simpa using thueMorseQuarto_complexity_two_pow 4 (by decide)

example : wordFactorComplexity thueMorseQuarto 32 = 102 ∧
    wordFactorComplexity thueMorse 32 = 94 ∧
    (InfiniteWord.factorSet thueMorseQuarto 32 \
      InfiniteWord.factorSet thueMorse 32).ncard = 8 := by
  have h : wordFactorComplexity thueMorseQuarto 32 = 102 ∧
      wordFactorComplexity thueMorseQuarto 32 = wordFactorComplexity thueMorse 32 + 8 ∧
      (InfiniteWord.factorSet thueMorseQuarto 32 \
        InfiniteWord.factorSet thueMorse 32).ncard = 8 := by
    simpa using thueMorseQuarto_complexity_two_pow 5 (by decide)
  omega

end MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityTwoPow
