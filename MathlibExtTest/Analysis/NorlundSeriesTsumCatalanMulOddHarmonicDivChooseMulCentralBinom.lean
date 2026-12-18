/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumCatalanMulOddHarmonicDivChooseMulCentralBinom
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete odd harmonic Catalan series

## Main results

The examples specialize
`MetaMathlibExt.tsum_catalan_mul_odd_harmonic_div_choose_mul_centralBinom`
at the positive parameters `1` and `2`.

## References

Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343).
-/

namespace MathlibExtTest.Analysis
namespace NorlundSeriesTsumCatalanMulOddHarmonicDivChooseMulCentralBinom

example :
    ∑' n : ℕ, (catalan n : ℝ) * (∑ j ∈ Finset.range (n + 1), 1 / (2 * (j : ℝ) + 1)) /
        (((n + 1).choose 1 : ℝ) * ((n + 1).centralBinom : ℝ)) = Real.pi ^ 2 / 12 := by
  have h := MetaMathlibExt.tsum_catalan_mul_odd_harmonic_div_choose_mul_centralBinom
    (m := 1) (by norm_num)
  convert h using 1
  norm_num
  ring

example :
    ∑' n : ℕ, (catalan n : ℝ) * (∑ j ∈ Finset.range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
        (((n + 2).choose 2 : ℝ) * ((n + 2).centralBinom : ℝ)) =
      Real.pi ^ 2 / 12 + Real.log 2 - 5 / 4 := by
  have h := MetaMathlibExt.tsum_catalan_mul_odd_harmonic_div_choose_mul_centralBinom
    (m := 2) (by norm_num)
  convert h using 1
  norm_num [harmonic, Finset.sum_range_succ, Nat.centralBinom]
  ring

end NorlundSeriesTsumCatalanMulOddHarmonicDivChooseMulCentralBinom
end MathlibExtTest.Analysis
