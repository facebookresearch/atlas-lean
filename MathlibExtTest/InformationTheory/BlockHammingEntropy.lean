/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlockHammingEntropy
import MathlibExt.InformationTheory.ConditionalMutualInformation
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

open InformationTheory Real

private abbrev W := Fin 2 → Fin 3

-- A single fair bit controls both ternary symbols: both mismatch or neither does. The
-- expected Hamming distance is one, not two independent Bernoulli trials.
private def correlated (b : Bool) : W × W :=
  (fun _ ↦ if b then 1 else 0, fun _ ↦ 0)

example : let p := (PMF.uniformFintype Bool).map correlated
    finiteConditionalEntropy (p.map (Equiv.prodComm _ _)) ≤ 3 := by
  intro p
  have h := finiteConditionalEntropy_le_blockHamming p (by decide)
  have hm : (∑ z, (p z).toReal * (hammingDist z.1 z.2 : ℝ)) = 1 := by
    rw [← sum_toReal_mul_comp (PMF.uniformFintype Bool) correlated
      (fun z ↦ (hammingDist z.1 z.2 : ℝ)), Fintype.sum_bool]
    have ht : hammingDist (correlated true).1 (correlated true).2 = 2 := by decide
    have hf : hammingDist (correlated false).1 (correlated false).2 = 0 := by decide
    norm_num [ht, hf, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  dsimp only at h
  rw [hm] at h
  norm_num [Real.logb_self_eq_one one_lt_two] at h
  rw [one_div, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne'] at h
  norm_num at h
  exact h

-- With no errors, the observed block determines the source even when all of its coordinates
-- are dependent. Zero atoms and both possible endpoint entropies cause no difficulty.
example (q : PMF W) :
    let p := q.map (fun x ↦ (x,x))
    finiteConditionalEntropy (p.map (Equiv.prodComm _ _)) = 0 := by
  intro p
  have h := finiteConditionalEntropy_le_blockHamming p (by decide)
  have hm : (∑ z, (p z).toReal * (hammingDist z.1 z.2 : ℝ)) = 0 := by
    rw [← sum_toReal_mul_comp q (fun x ↦ (x,x)) (fun z ↦ (hammingDist z.1 z.2 : ℝ))]
    simp
  apply le_antisymm _ (finiteConditionalEntropy_nonneg _)
  simpa [hm] using h
