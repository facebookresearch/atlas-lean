/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.TaxonRatioInvariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the invariance of taxon-ratio fold changes

Two taxa with abundances `(1, 3)` in one sample and `(2, 2)` in the other, measured with the
efficiencies `(5, 1)`: the observed and true ratio changes are both `1/3`.
-/

namespace DomainsTest.Biology.Omics.TaxonRatioInvariance

open MathlibExt.Biology.Omics.MultiplicativeMeasurement

example : (1 : ℝ) / 3 / (2 / 2) = 1 / 3 := by norm_num

example :
    ((![1, 3] : Fin 2 → ℝ) 0 * (![5, 1] : Fin 2 → ℝ) 0 /
          ∑ k, (![1, 3] : Fin 2 → ℝ) k * (![5, 1] : Fin 2 → ℝ) k) /
        ((![1, 3] : Fin 2 → ℝ) 1 * (![5, 1] : Fin 2 → ℝ) 1 /
          ∑ k, (![1, 3] : Fin 2 → ℝ) k * (![5, 1] : Fin 2 → ℝ) k) /
      (((![2, 2] : Fin 2 → ℝ) 0 * (![5, 1] : Fin 2 → ℝ) 0 /
          ∑ k, (![2, 2] : Fin 2 → ℝ) k * (![5, 1] : Fin 2 → ℝ) k) /
        ((![2, 2] : Fin 2 → ℝ) 1 * (![5, 1] : Fin 2 → ℝ) 1 /
          ∑ k, (![2, 2] : Fin 2 → ℝ) k * (![5, 1] : Fin 2 → ℝ) k)) = 1 / 3 := by
  rw [ratio_foldChange_eq.1 ![1, 3] ![2, 2] ![5, 1] (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num) 0 1]
  norm_num

end DomainsTest.Biology.Omics.TaxonRatioInvariance
