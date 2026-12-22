/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.BAFRegression
import Mathlib.Tactic.NormNum

/-! Concrete finite-mixture and conditional-label checks. -/

open MathlibExt.Probability.Statistics.BAFRegression

namespace BAFRegressionTest

-- The same mixture fraction gives different AA and BB baselines.
example : conditionalMean .aa (1 / 2) (1 / 4) = 1 / 8 := by
  rw [conditionalMean_aa]
  norm_num

example : conditionalMean .bb (1 / 2) (1 - 3 / 4) = 5 / 8 := by
  rw [conditionalMean_bb]
  norm_num

-- An AA observation shifts most of the posterior toward B being the minor label.
example : posteriorLabel (1 / 4) true = 9 / 10 := by
  rw [posteriorLabel_true]
  norm_num

example : posteriorLabel (1 / 4) false = 1 / 10 := by
  rw [posteriorLabel_false]
  norm_num

-- Treating B as always minor gives a different model from exchangeable labels.
example : conditionalMean .aa 1 (1 / 4) ≠ exchangeableMean 1 (1 / 4) := by
  rw [conditionalMean_aa, exchangeableMean_eq]
  norm_num

-- At equal allele frequencies the posterior weighting does not change the share.
example : exchangeableMean (1 / 2) (1 / 2) = 1 / 4 := by
  rw [exchangeableMean_eq]
  norm_num

-- The signed covariate and genotype offset enter the design in the intended order.
example :
    (regressionDesign (fun _ : Unit => Homozygote.bb) (fun _ => 1 / 4)).mulVec
        ![1, 1 / 2, -1] () = 5 / 8 := by
  rw [regressionDesign_mulVec _ _ ⟨1, 1 / 2, -1⟩]
  rw [← conditionalMean_eq_fittedMean]
  have h : (1 / 4 : ℝ) = 1 - 3 / 4 := by norm_num
  rw [h, conditionalMean_bb]
  norm_num

-- On an identity design the normal equations keep the actual response coordinates.
example : olsCoefficients (1 : Matrix (Fin 3) (Fin 3) ℝ) ![1, 2, 3] 1 = 2 := by
  rw [olsCoefficients_one]
  simp

end BAFRegressionTest
