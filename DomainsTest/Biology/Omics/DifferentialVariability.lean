/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.DifferentialVariability

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Domains.Biology.Omics.ResidualOverdispersion Domains.Biology.Omics.DifferentialVariability

namespace DomainsTest.Biology.Omics.DifferentialVariability

/-- A posterior concentrated on the increase `ε^A - ε^B = 1`. -/
def up : Measure (ℝ × ℝ) := Measure.dirac (1, 0)

/-- A symmetric posterior: `ε^A - ε^B = ±1` with probability `1/2` each. -/
def split : Measure (ℝ × ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1, 0) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0, 1)

theorem split_tail : tailProb split (1 / 2) = 1 := by
  norm_num [tailProb, split, Measure.real, Measure.dirac_apply, ENNReal.inv_two_add_inv_two]

theorem split_up : upProb split = 1 / 2 := by
  norm_num [upProb, split, Measure.real, Measure.dirac_apply]

theorem split_sign : signStatistic split = 0 := by
  rw [signStatistic, split_up]
  norm_num

theorem up_tail : tailProb up (1 / 2) = 1 := by
  norm_num [tailProb, up, Measure.real, Measure.dirac_apply]

theorem up_sign : signStatistic up = 1 := by
  norm_num [signStatistic, upProb, up, Measure.real, Measure.dirac_apply]

-- The tail rule at `ψ₀ = 1/2` calls the symmetric posterior; the zero-tolerance rule does not.
example : IsDifferentiallyVariable split (1 / 2) (9 / 10) := by
  rw [isDifferentiallyVariable_iff_of_ne_zero split (by norm_num), split_tail]
  norm_num

example : ¬IsDifferentiallyVariable split 0 (9 / 10) := by
  rw [isDifferentiallyVariable_zero_iff, split_up]
  norm_num

-- A posterior with all mass on an increase is called by both branches.
example : IsDifferentiallyVariable up 0 (9 / 10) := by
  simp only [IsDifferentiallyVariable, ↓reduceIte, up_sign]
  norm_num

example : IsDifferentiallyVariable up (1 / 2) (9 / 10) := by
  rw [isDifferentiallyVariable_iff_of_ne_zero up (by norm_num), up_tail]
  norm_num

-- A tolerance above the change, `ψ₀ = 2`, calls nothing: `Q(|ε^A - ε^B| > 2) = 0`.
example : ¬IsDifferentiallyVariable up 2 0 := by
  rw [isDifferentiallyVariable_iff_of_ne_zero up (by norm_num)]
  norm_num [tailProb, up, Measure.real, Measure.dirac_apply]

-- At threshold `1` no gene is called, whatever the posterior.
example : ¬IsDifferentiallyVariable (Measure.dirac ((1 : ℝ), (0 : ℝ))) 0 1 :=
  not_isDifferentiallyVariable_of_one_le _ 0 le_rfl

example (h : IsDifferentiallyVariable split (1 / 2) (9 / 10)) :
    IsDifferentiallyVariable split (1 / 2) (1 / 2) :=
  isDifferentiallyVariable_of_threshold_le (by norm_num) h

example (h : IsDifferentiallyVariable (Measure.dirac ((1 : ℝ), (0 : ℝ))) (1 / 2) (9 / 10)) :
    IsDifferentiallyVariable (Measure.dirac ((1 : ℝ), (0 : ℝ))) (1 / 4) (9 / 10) :=
  isDifferentiallyVariable_of_tolerance_le (by norm_num) (by norm_num) h

-- Without ties, the zero-tolerance rule compares `Q(increase)` and `Q(decrease)`.
example : IsDifferentiallyVariable (Measure.dirac ((1 : ℝ), (0 : ℝ))) 0 (9 / 10) ↔
    9 / 10 < |upProb (Measure.dirac ((1 : ℝ), (0 : ℝ))) -
      (Measure.dirac ((1 : ℝ), (0 : ℝ))).real {p | p.1 - p.2 < 0}| :=
  isDifferentiallyVariable_zero_iff_abs_sub _ (by simp [Measure.dirac_apply]) _

end DomainsTest.Biology.Omics.DifferentialVariability
