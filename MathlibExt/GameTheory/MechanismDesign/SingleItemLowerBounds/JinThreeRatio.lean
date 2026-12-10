/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinOptimal
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserveBenchmark

@[expose] public section

/-! # The OPT versus AR ratio in Jin et al.'s three-buyer instance

Jin, Lu, Tang and Xiao report `OPT ≈ 2.1361` and `AR = 1` for their three-buyer instance. With
the optimal-revenue supremum `jinThreeSPM` (`jinThree_isLUB_optimalRevenue`) and the anonymous
reserve benchmark equal to `1` (`jinThree_anonymousReserveBenchmark_eq`), the ratio of the two
is exactly `jinThreeSPM` (`jinThree_optimal_div_reserveBenchmark_eq`), which lies in
`(2.13605, 2.13615)`, strictly inside the rounding cell of the published `2.1361`
(`jinThree_optimal_div_reserveBenchmark_round`).

For mechanisms (`jinThree_optimal_ratio_sharp`): every admissible mechanism
(`IsBayesianAdmissible`) earns at most `jinThreeSPM` times the benchmark, and for every
`0 ≤ c < jinThreeSPM` some admissible mechanism earns more than `c` times it. The supremum is a
least upper bound; whether some admissible mechanism attains it is not established here.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, Theorem 3 of the author version,
arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **OPT / AR in the three-buyer instance.** In the three-buyer instance `jinThreeLaws`, the
ratio `jinThreeSPM / (anonymousReserveBenchmark jinThreeLaws).toReal` equals `jinThreeSPM`
(because `anonymousReserveBenchmark jinThreeLaws = 1`).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof
of Theorem 3 (the OPT formula and AR = 1). The exact equality for `jinThreeLaws` is derived here
from `jinThree_anonymousReserveBenchmark_eq`. -/
theorem jinThree_optimal_div_reserveBenchmark_eq :
    jinThreeSPM / (anonymousReserveBenchmark jinThreeLaws).toReal = jinThreeSPM := by
  rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.toReal_ofReal zero_le_one, div_one]

/-- In the three-buyer instance `jinThreeLaws`, `jinThreeSPM / (anonymousReserveBenchmark
jinThreeLaws).toReal` lies strictly inside the four-decimal rounding cell `(2.13605, 2.13615)`
of `2.1361`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof
of Theorem 3 and Figure 4 (the reported approximation). The strict rounding interval is derived
here for `v₁ = 15699/10000` and the chosen root `v₂ = jinThreeV₂`. -/
theorem jinThree_optimal_div_reserveBenchmark_round :
    jinThreeSPM / (anonymousReserveBenchmark jinThreeLaws).toReal ∈
      Ioo (213605 / 100000) (213615 / 100000) := by
  rw [jinThree_optimal_div_reserveBenchmark_eq]
  exact jinThreeSPM_mem

/-- **Sharp OPT/AR ratio bounds for mechanisms in the three-buyer instance.** In `jinThreeLaws`,
every mechanism `(p, x)` satisfying `IsBayesianAdmissible jinThreeLaws p x` has `ENNReal.ofReal`
of its expected total payment at most `ENNReal.ofReal jinThreeSPM * anonymousReserveBenchmark
jinThreeLaws`, and for every `0 ≤ c < jinThreeSPM` there exists an `IsBayesianAdmissible
jinThreeLaws` mechanism whose `ENNReal.ofReal` expected total payment strictly exceeds
`ENNReal.ofReal c * anonymousReserveBenchmark jinThreeLaws`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof
of Theorem 3 (the OPT formula and AR = 1). The upper bound for every Bayesian-admissible
mechanism and the strict lower witnesses for every `0 ≤ c < jinThreeSPM` are derived here from
`jinThree_isLUB_optimalRevenue` for this law. -/
theorem jinThree_optimal_ratio_sharp :
    (∀ p x, IsBayesianAdmissible jinThreeLaws p x →
      ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws) ≤
        ENNReal.ofReal jinThreeSPM * anonymousReserveBenchmark jinThreeLaws) ∧
      ∀ c, 0 ≤ c → c < jinThreeSPM → ∃ p x, IsBayesianAdmissible jinThreeLaws p x ∧
        ENNReal.ofReal c * anonymousReserveBenchmark jinThreeLaws <
          ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws) := by
  rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]
  simp only [mul_one]
  constructor
  · intro p x hM
    exact ENNReal.ofReal_le_ofReal (jinThree_optimalRevenue_le hM)
  · intro c hc0 hc
    obtain ⟨_, ⟨p, x, hM, hR⟩, hlt⟩ := jinThree_isLUB_optimalRevenue.exists_between hc
    refine ⟨p, x, hM, ?_⟩
    rw [hR]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mpr hlt.1

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
