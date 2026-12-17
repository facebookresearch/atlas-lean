/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.NorlundSeriesTsumFourPowMulOddHarmonicDivSuccMulChooseMulCentralBinom

/-!
# Positive-parameter evaluations of the odd harmonic series

`MathlibExtTest.Analysis.NorlundSeriesTsumFourPowMulOddHarmonicDivSuccMulChooseMulCentralBinom.parameter_two`
and `MathlibExtTest.Analysis.NorlundSeriesTsumFourPowMulOddHarmonicDivSuccMulChooseMulCentralBinom.parameter_three`
check two positive parameters with nonzero finite harmonic corrections.
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumFourPowMulOddHarmonicDivSuccMulChooseMulCentralBinom

@[expose] public section

public theorem parameter_two :
    ∑' n : ℕ, (4 : ℂ) ^ n * (∑ j ∈ Finset.range (n + 2), 1 / (2 * (j : ℂ) + 1)) /
        (((n : ℂ) + 1) * ((n + 2).choose 2 : ℂ) * ((n + 2).centralBinom : ℂ)) =
      (7 * riemannZeta 3 + 3 * riemannZeta 2 - 12) / 4 := by
  convert MetaMathlibExt.tsum_four_pow_mul_odd_harmonic_div_succ_mul_choose_mul_centralBinom
    (m := 2) (by decide) using 1
  norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  ring

public theorem parameter_three :
    ∑' n : ℕ, (4 : ℂ) ^ n * (∑ j ∈ Finset.range (n + 3), 1 / (2 * (j : ℂ) + 1)) /
        (((n : ℂ) + 1) * ((n + 3).choose 3 : ℂ) * ((n + 3).centralBinom : ℂ)) =
      (7 * riemannZeta 3 + 4 * riemannZeta 2 - 128 / 9) / 8 := by
  convert MetaMathlibExt.tsum_four_pow_mul_odd_harmonic_div_succ_mul_choose_mul_centralBinom
    (m := 3) (by decide) using 1
  norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  ring

end

end MathlibExtTest.Analysis.NorlundSeriesTsumFourPowMulOddHarmonicDivSuccMulChooseMulCentralBinom
