/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoClonePmfHypergeometric

/-!
# Tests of the hypergeometric clone size limit

An exponential population with death rate `1 / 2` exercises the zero-state limit and the
probability of a clone of size two.

## References

* M. D. Nicholson, T. Antal, *Universal asymptotic clone size distribution for general population
  growth*, Bull. Math. Biol. 78 (2016) 2243–2276, <https://doi.org/10.1007/s11538-016-0221-x>;
  numbering from arXiv:1604.04936v2: Corollary 1.
-/

open Real Filter Topology Set
open Domains.Biology.CancerGenomics.UniversalCloneSize
open Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoClonePmfHypergeometric

namespace DomainsTest.Biology.CancerGenomics.UniversalCloneSizeTendstoClonePmfHypergeometric

private noncomputable def population (t : ℝ) : ℝ := if t < 0 then 0 else exp t

private lemma population_growth : IsGrowthFunction population := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp [population, ht]
  · intro t ht
    simpa [population, not_lt_of_ge ht.le] using exp_pos t
  · apply ContinuousOn.congr continuous_exp.continuousOn
    intro t ht
    simp [population, not_lt_of_ge ht.le]
  · intro s hs t ht hst
    simpa [population, not_lt_of_ge hs.le, not_lt_of_ge ht.le] using exp_le_exp.2 hst
  · intro x hx
    refine ⟨exp (-x), exp_pos _, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop x] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt hx ht
    simp only [population, not_lt_of_ge ht0.le, not_lt_of_ge (sub_pos.2 ht).le, ↓reduceIte]
    rw [← exp_sub]
    congr 1
    ring

private lemma population_exponent :
    Tendsto (fun t => log (population t) / t) atTop (𝓝 (1 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [population, not_lt_of_ge ht.le, log_exp, div_self ht.ne']

example : Tendsto (fun t => clonePmf population (1 / 2) t 0) atTop
    (𝓝 (1 - (1 / 2) * ordinaryHypergeometric (1 : ℝ) 2 3 (1 / 2))) := by
  have h := (tendsto_clonePmf_hypergeometric population_growth population_exponent
    (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).1
  norm_num at h
  exact h

example : Tendsto (fun t => clonePmf population (1 / 2) t 2) atTop
    (𝓝 ((1 / 12) * ordinaryHypergeometric (2 : ℝ) 2 5 (1 / 2))) := by
  have h := (tendsto_clonePmf_hypergeometric population_growth population_exponent
    (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2 2 (by omega)
  norm_num [ascPochhammer_succ_eval,
    show Gamma (2 : ℝ) = 1 by convert Gamma_nat_eq_factorial 1 using 1 <;> norm_num] at h ⊢
  exact h

end DomainsTest.Biology.CancerGenomics.UniversalCloneSizeTendstoClonePmfHypergeometric
