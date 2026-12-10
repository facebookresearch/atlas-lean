/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.DeMoivreLaplaceZeroOne
public import MathlibExtTest.Probability.DeMoivreLaplace

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open MathlibExtTest.Probability.DeMoivreLaplace

namespace MathlibExtTest.Probability.DeMoivreLaplaceZeroOne

/-- Each fair coordinate flip is `0` with probability `1 / 2`. -/
theorem prob_fairCoinSeq_eq_zero (i : ℕ) :
    fairCoinSpace.real {ω | fairCoinSeq i ω = 0} = 1 / 2 := by
  have hX : Measurable (fairCoinSeq i) := measurable_coin.comp (measurable_pi_apply i)
  have h01 : ∀ ω, fairCoinSeq i ω = 0 ∨ fairCoinSeq i ω = 1 := fun ω => coin_mem_zero_one (ω i)
  have hE : fairCoinSeq i = (fairCoinSeq i ⁻¹' {1}).indicator 1 := by
    funext ω
    rcases h01 ω with h | h <;> simp [h]
  have h1 : fairCoinSpace.real (fairCoinSeq i ⁻¹' {1}) = 1 / 2 := by
    have := integral_fairCoinSeq i
    rwa [hE, integral_indicator_one (hX (measurableSet_singleton 1))] at this
  have hcompl : {ω | fairCoinSeq i ω = 0} = (fairCoinSeq i ⁻¹' {1})ᶜ := by
    ext ω
    rcases h01 ω with h | h <;> simp [h]
  rw [hcompl, probReal_compl_eq_one_sub (hX (measurableSet_singleton 1)), h1]
  norm_num

/-- End-to-end check: fair coin flips are `0` with probability `1 / 2`, so their standardized
sums with mean `1 / 2` converge in distribution to the standard normal law. -/
theorem deMoivreLaplace_fair_coin_of_prob_zero :
    TendstoInDistribution (fun n ω => deMoivreLaplaceStandardized fairCoinSeq (1 - 1 / 2) n ω)
      atTop (id : ℝ → ℝ) (fun _ => fairCoinSpace) (gaussianReal 0 1) :=
  deMoivreLaplace_tendstoInDistribution_of_prob_zero
    (fun i => measurable_coin.comp (measurable_pi_apply i))
    (fun i ω => coin_mem_zero_one (ω i)) iIndepFun_fairCoinSeq prob_fairCoinSeq_eq_zero
    (by norm_num) (by norm_num)

end MathlibExtTest.Probability.DeMoivreLaplaceZeroOne
