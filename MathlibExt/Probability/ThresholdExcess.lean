/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.HellySelection

/-!
# Exact law of threshold excesses

`MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf` computes the CDF of the excess
above a threshold with positive exceedance probability. The proof evaluates the conditional
mass using the empty intersection for negative excesses and the interval `(u, u + y]` otherwise.

## Main results

* `MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf`: the exact excess law for a
  distribution function `F`, a threshold `u` with `F u < 1`, and every real argument `y`.

## Source

QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13
([exact excess law][source]).

[source]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24
-/

public section

open ProbabilityTheory

namespace MathlibExt.Probability.ThresholdExcess

/-- **Exact law of threshold excesses.** For a real CDF `F` and a threshold `u` with
`F u < 1`, the CDF of the excess
`X - u` conditional on `X > u` is zero for `y < 0` and equals
`(F (u + y) - F u) / (1 - F u)` for `y ≥ 0`. Here `X` is the identity random
variable on `ℝ` with law `F.measure`; conditional event masses are converted to `ℝ`
using `ENNReal.toReal`.

Definition 5.13 displays the quotient for `0 ≤ y < x_F − u`, where `x_F` is the
right endpoint. This statement gives the CDF on all of `ℝ`, including zero below
zero and one at or above a finite upper endpoint.

Source: QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13
([exact excess law][source]).

[source]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24 -/
public theorem thresholdExcessCdf (F : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (u : ℝ) (hu : F u < 1) (y : ℝ) :
    (cond F.measure (Set.Ioi u) {x : ℝ | x - u ≤ y}).toReal =
      if y < 0 then 0 else (F (u + y) - F u) / (1 - F u) := by
  rw [cond_apply measurableSet_Ioi]
  by_cases hy : y < 0
  · have hinter : Set.Ioi u ∩ {x : ℝ | x - u ≤ y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxy⟩
      exact (not_le_of_gt (lt_trans hy (sub_pos.mpr hx))) hxy
    rw [hinter]
    simp [hy]
  · have hy_nonneg : 0 ≤ y := le_of_not_gt hy
    have hinter : Set.Ioi u ∩ {x : ℝ | x - u ≤ y} = Set.Ioc u (u + y) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioc,
        sub_le_iff_le_add, add_comm y]
    rw [ite_eq_right hy, hinter, F.measure_Ioc, F.measure_Ioi hF.tendsto_atTop,
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu.le),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono (le_add_of_nonneg_right hy_nonneg))),
      div_eq_mul_inv, mul_comm]

end MathlibExt.Probability.ThresholdExcess
