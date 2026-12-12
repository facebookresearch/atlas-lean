/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ExpectedAdditiveFraction
import Mathlib.Tactic.NormNum

/-!
# Tests for the expected additive fraction at a locus with dominance

At `a = 3`, `d = 1` the uniform expectations are `46/15` and `2/15`, the uniform fraction is
`23/24`, and the ratio of scaled neutral expectations tends to `28`. At `N = 7` the neutral
density is a probability density integrating to `1`, and it is nonnegative at `p = 1/2`.
Under complete dominance (`a = d = 2`) the fraction at `p = 1/2` is `2/3`, the uniform
fraction is `3/4`, and the neutral limiting fraction is `4/5`. Under pure overdominance
(`a = 0`, `d = 1`) the pointwise fraction tends to one at both endpoints. The normalizer at
`N = 7` is `log 13`.
-/

@[expose] public section

open WantedExt.Biology.ExpectedAdditiveFractionWanted
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open Filter MeasureTheory
open scoped Topology

namespace DomainsTest.Biology.StatisticalGenetics.ExpectedAdditiveFraction

/-- Uniform `V_A` expectation at `a = 3`, `d = 1` is `46/15`. -/
example : uniformExpectation (fun p => addVar (biallelicFreq p) (biallelicValue 3 1)) =
    46 / 15 := by
  have h := (expectedAdditiveFraction_eq 3 1 (by norm_num)).1
  rw [h]
  norm_num

/-- Uniform `V_D` expectation at `a = 3`, `d = 1` is `2/15`. -/
example : uniformExpectation (fun p => domVar (biallelicFreq p) (biallelicValue 3 1)) =
    2 / 15 := by
  have h := (expectedAdditiveFraction_eq 3 1 (by norm_num)).2.1
  rw [h]
  norm_num

/-- Uniform additive fraction at `a = 3`, `d = 1` is `23/24`. -/
example : expectedAdditiveFraction uniformExpectation 3 1 = 23 / 24 := by
  have h := (expectedAdditiveFraction_eq 3 1 (by norm_num)).2.2.1
  rw [h]
  norm_num

/-- The neutral density at `N = 7` integrates to `1`. -/
example : neutralExpectation 7 (fun _ => 1) = 1 :=
  ((expectedAdditiveFraction_eq 3 1 (by norm_num)).2.2.2.1 7 (by norm_num)).2.2

/-- The neutral density at `N = 7` is interval integrable. -/
example : IntervalIntegrable (neutralDensity 7) volume (neutralCutoff 7)
    (1 - neutralCutoff 7) :=
  ((expectedAdditiveFraction_eq 3 1 (by norm_num)).2.2.2.1 7 (by norm_num)).2.1

/-- The neutral density at `N = 7` is nonnegative at `p = 1/2`. -/
example : 0 ≤ neutralDensity 7 (1 / 2) := by
  have h4 := (expectedAdditiveFraction_eq 3 1 (by norm_num)).2.2.2.1 7 (by norm_num)
  exact h4.1 (1 / 2) (by norm_num [neutralCutoff])

/-- Under complete dominance the fraction at `p = 1/2` is `2/3`. -/
example : additiveFraction 2 2 (1 / 2) = 2 / 3 :=
  ((expectedAdditiveFraction_eq 2 2 (by norm_num)).2.2.2.2.2.2.2.2.1 rfl).1

/-- Under complete dominance the uniform fraction is `3/4`. -/
example : expectedAdditiveFraction uniformExpectation 2 2 = 3 / 4 :=
  ((expectedAdditiveFraction_eq 2 2 (by norm_num)).2.2.2.2.2.2.2.2.1 rfl).2.1

/-- Under complete dominance the neutral limiting fraction is `4/5`. -/
example : Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) 2 2)
    atTop (𝓝 (4 / 5 : ℝ)) :=
  ((expectedAdditiveFraction_eq 2 2 (by norm_num)).2.2.2.2.2.2.2.2.1 rfl).2.2.1

/-- Under pure overdominance the pointwise fraction tends to one at `0`. -/
example : Tendsto (additiveFraction 0 1) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) :=
  ((expectedAdditiveFraction_eq 0 1 (by norm_num)).2.2.2.2.2.2.2.2.2 rfl).1

/-- Under pure overdominance the pointwise fraction tends to one at `1`. -/
example : Tendsto (additiveFraction 0 1) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) :=
  ((expectedAdditiveFraction_eq 0 1 (by norm_num)).2.2.2.2.2.2.2.2.2 rfl).2

/-- Ratio of scaled neutral expectations at `a = 3`, `d = 1` tends to `28`. -/
example : Tendsto (fun N : ℕ => (neutralNormalizer N *
    neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue 3 1))) /
    (neutralNormalizer N *
      neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue 3 1))))
    atTop (𝓝 (28 : ℝ)) := by
  have h6 := (expectedAdditiveFraction_eq 3 1 (by norm_num)).2.2.2.2.2.1
  have h7 := (expectedAdditiveFraction_eq 3 1 (by norm_num)).2.2.2.2.2.2.1
  have hdiv := h6.div h7 (by norm_num : ((1 : ℝ) ^ 2 / 3) ≠ 0)
  have hval : (3 ^ 2 + 1 ^ 2 / 3) / (1 ^ 2 / 3) = (28 : ℝ) := by norm_num
  have h' : Tendsto (fun N : ℕ => (neutralNormalizer N *
      neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue 3 1))) /
      (neutralNormalizer N *
        neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue 3 1))))
      atTop (𝓝 ((3 ^ 2 + 1 ^ 2 / 3) / (1 ^ 2 / 3))) := hdiv
  simpa only [hval] using h'

/-- The neutral normalizer at `N = 7` is `log 13`. -/
example : neutralNormalizer 7 = Real.log 13 := by
  simp only [neutralNormalizer, neutralCutoff]
  congr 1
  norm_num

end DomainsTest.Biology.StatisticalGenetics.ExpectedAdditiveFraction
