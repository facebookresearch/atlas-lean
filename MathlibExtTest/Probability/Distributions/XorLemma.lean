/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.XorLemma
import MathlibExt.Probability.MarkovChain.PermutationTupleKernel

open MathlibExt.Probability.XorConstruction MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.PermutationTupleKernel MathlibExt.Probability.MarkovMixing

-- Point masses at different points are at distance one.
private theorem totalVariationDist_pure_false_pure_true :
    totalVariationDist (PMF.pure false).toMeasure (PMF.pure true).toMeasure = 1 := by
  rw [totalVariationDist_toMeasure_eq_tvDist, tvDist_eq_sum_abs_sub_div_two]
  simp [PMF.pure_apply]

-- A point mass and the uniform law on `Bool` are at distance one half.
private theorem totalVariationDist_pure_false_uniform :
    totalVariationDist (PMF.pure false).toMeasure (PMF.uniformFintype Bool).toMeasure =
      1 / 2 := by
  rw [totalVariationDist_toMeasure_eq_tvDist, tvDist_eq_sum_abs_sub_div_two]
  norm_num [PMF.pure_apply, PMF.uniformFintype_apply]

-- For distinct point masses the parity is read off the sample, so the two XOR laws stay at
-- distance one at every arity.
example (n : ℕ) :
    totalVariationDist (xorLaw (PMF.pure false) (PMF.pure true) n false).toMeasure
      (xorLaw (PMF.pure false) (PMF.pure true) n true).toMeasure = 1 := by
  rw [(totalVariationDist_xorLaw _ _ n).2, totalVariationDist_pure_false_pure_true, one_pow]

-- A distance strictly between zero and one decays geometrically with the number of coordinates.
example (n : ℕ) :
    totalVariationDist (xorLaw (PMF.pure false) (PMF.uniformFintype Bool) n false).toMeasure
      (xorLaw (PMF.pure false) (PMF.uniformFintype Bool) n true).toMeasure =
      (1 / 2) ^ (n + 1) := by
  rw [(totalVariationDist_xorLaw _ _ n).2, totalVariationDist_pure_false_uniform]

-- Equal input laws give XOR laws at distance zero.
example (p : PMF Bool) (n : ℕ) :
    totalVariationDist (xorLaw p p n false).toMeasure (xorLaw p p n true).toMeasure = 0 := by
  rw [(totalVariationDist_xorLaw p p n).2, totalVariationDist_self, zero_pow n.succ_ne_zero]

-- At arity two the masses of the all-false sample differ by `2⁻¹ * 1 * 1 = 1/2`.
example :
    (xorLaw (PMF.pure false) (PMF.pure true) 1 false (fun _ ↦ false)).toReal -
      (xorLaw (PMF.pure false) (PMF.pure true) 1 true (fun _ ↦ false)).toReal = 1 / 2 := by
  rw [(totalVariationDist_xorLaw (PMF.pure false) (PMF.pure true) 1).1]
  simp [PMF.pure_apply]
