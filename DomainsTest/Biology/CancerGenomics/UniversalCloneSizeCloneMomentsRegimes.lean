/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.UniversalCloneSizeCloneMomentsRegimes
import DomainsTest.Biology.CancerGenomics.UniversalCloneSize

/-!
# Tests for clone moment regimes

Six concrete exponential-growth instances of
`WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes`,
with death rate `1 / 2` and positive growth exponents on both sides of each threshold.

## References

* M. D. Nicholson, T. Antal, *Universal asymptotic clone size distribution for general population
  growth*, Bull. Math. Biol. 78 (2016) 2243–2276, <https://doi.org/10.1007/s11538-016-0221-x>;
  numbering from arXiv:1604.04936v2: Definition 1, Theorem 2, Corollaries 1 and 3, and
  Appendix D.
-/

@[expose] public section

open Real Filter Topology Asymptotics
open Domains.Biology.CancerGenomics.UniversalCloneSize
open DomainsTest.Biology.CancerGenomics.UniversalCloneSize

namespace DomainsTest.Biology.CancerGenomics.UniversalCloneSizeCloneMomentsRegimes

example : Tendsto (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf (expGrowth 2) (1 / 2) t k)
    atTop (𝓝 (4 / 3)) := by
  have h := WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes
    (isGrowthFunction_expGrowth (by norm_num : (0 : ℝ) ≤ 2)) (tendsto_log_expGrowth 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  convert h.1 (by norm_num) using 1; norm_num

example : ∃ s : ℝ → ℝ, Tendsto (fun t => log (s t) / t) atTop (𝓝 0) ∧
    Tendsto s atTop atTop ∧
    (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf (expGrowth (1 / 2)) (1 / 2) t k) ~[atTop] s := by
  have h := WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes
    (isGrowthFunction_expGrowth (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (tendsto_log_expGrowth (1 / 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  exact h.2.1 (by norm_num)

example : ∃ s : ℝ → ℝ, Tendsto (fun t => log (s t) / t) atTop (𝓝 0) ∧
    (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf (expGrowth (1 / 4)) (1 / 2) t k) ~[atTop]
      fun t => exp ((1 / 4) * t) * s t := by
  have h := WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes
    (isGrowthFunction_expGrowth (by norm_num : (0 : ℝ) ≤ 1 / 4))
    (tendsto_log_expGrowth (1 / 4)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  convert h.2.2.1 (by norm_num) using 1; norm_num

example : Tendsto (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf (expGrowth 2) (1 / 2) t k -
    (∑' k : ℕ, (k : ℝ) * clonePmf (expGrowth 2) (1 / 2) t k) ^ 2)
    atTop (𝓝 (20 / 9)) := by
  have h := WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes
    (isGrowthFunction_expGrowth (by norm_num : (0 : ℝ) ≤ 2)) (tendsto_log_expGrowth 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  convert h.2.2.2.1 (by norm_num) using 1; norm_num

example : ∃ s : ℝ → ℝ, Tendsto (fun t => log (s t) / t) atTop (𝓝 0) ∧
    Tendsto s atTop atTop ∧
    (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf (expGrowth 1) (1 / 2) t k -
      (∑' k : ℕ, (k : ℝ) * clonePmf (expGrowth 1) (1 / 2) t k) ^ 2) ~[atTop] s := by
  have h := WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes
    (isGrowthFunction_expGrowth (by norm_num : (0 : ℝ) ≤ 1)) (tendsto_log_expGrowth 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact h.2.2.2.2.1 (by norm_num)

example : ∃ s : ℝ → ℝ, Tendsto (fun t => log (s t) / t) atTop (𝓝 0) ∧
    (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf (expGrowth (3 / 4)) (1 / 2) t k -
      (∑' k : ℕ, (k : ℝ) * clonePmf (expGrowth (3 / 4)) (1 / 2) t k) ^ 2) ~[atTop]
        fun t => exp ((1 / 4) * t) * s t := by
  have h := WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes
    (isGrowthFunction_expGrowth (by norm_num : (0 : ℝ) ≤ 3 / 4))
    (tendsto_log_expGrowth (3 / 4)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  convert h.2.2.2.2.2 (by norm_num) using 1; norm_num

end DomainsTest.Biology.CancerGenomics.UniversalCloneSizeCloneMomentsRegimes
