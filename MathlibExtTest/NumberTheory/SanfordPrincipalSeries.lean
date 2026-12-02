/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.RogersDilog
import MathlibExt.NumberTheory.SanfordSymmetricSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt Real

namespace SanfordPrincipalSeriesTest

private noncomputable def term (a b : ℝ) (n : ℕ) : ℝ :=
  a * b * (a - b) ^ 2 * (1 - a) ^ n * (1 - b) ^ n /
    (a * (1 - b) ^ (n + 1) - b * (1 - a) ^ (n + 1)) ^ 2

-- Independently compute the entire left-hand side using the complementary-parameter series,
-- then evaluate L(1/2) using reflection.
private theorem series_value :
    ∑' n : ℕ, rogersDilog (term (2 / 3) (1 / 3) n) = π ^ 2 / 12 := by
  have h := rogersDilog_sanford_symmetric_series (a := 1 / 3) (by norm_num) (by norm_num)
  simp only [← rogersDilog_eq_tsum_add_log_mul_log] at h
  norm_num at h
  have hhalf := rogersDilog_reflection (x := 1 / 2) (by constructor <;> norm_num)
  norm_num at hhalf
  rw [← show rogersDilog (1 / 2) = π ^ 2 / 12 by linarith, ← h]
  apply tsum_congr
  intro n
  dsimp only [term]
  congr 1
  simp only [show (2 / 3 - 1 / 3 : ℝ) = 1 / 3 by norm_num,
    show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num, show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
  simp only [pow_succ _ (n + 1), pow_succ _ n]
  congr 1 <;> ring

-- Compute the right-hand side from the arguments 2/3, 1/3 and 1/2, without the series theorem.
private theorem endpoint_value :
    rogersDilog (2 / 3) + rogersDilog (1 / 3) -
      rogersDilog (|(2 / 3 : ℝ) - 1 / 3| / (1 - min (2 / 3) (1 / 3))) = π ^ 2 / 12 := by
  norm_num [min_def]
  have hpair := rogersDilog_reflection (x := 2 / 3) (by constructor <;> norm_num)
  have hhalf := rogersDilog_reflection (x := 1 / 2) (by constructor <;> norm_num)
  norm_num at hpair hhalf
  linarith

example : ∑' n : ℕ, rogersDilog (term (2 / 3) (1 / 3) n) =
    rogersDilog (2 / 3) + rogersDilog (1 / 3) -
      rogersDilog (|(2 / 3 : ℝ) - 1 / 3| / (1 - min (2 / 3) (1 / 3))) :=
  series_value.trans endpoint_value.symm

-- The noncomplementary input (3/4, 1/2) has its next pair (3/5, 1/5).
-- Compute the first two series arguments and verify the first telescoping step independently.
example : term (3 / 4) (1 / 2) 0 = 3 / 8 ∧ term (3 / 4) (1 / 2) 1 = 3 / 25 ∧
    rogersDilog (term (3 / 4) (1 / 2) 0) =
      rogersDilog (3 / 4) + rogersDilog (1 / 2) - (rogersDilog (3 / 5) + rogersDilog (1 / 5)) := by
  have h₀ : term (3 / 4) (1 / 2) 0 = 3 / 8 := by norm_num [term]
  refine ⟨h₀, by norm_num [term], ?_⟩
  have h := rogersDilog_five_term (x := 3 / 4) (y := 1 / 2)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
  rw [h₀]
  norm_num at h
  linarith

-- A client of the principal theorem with a < b uses the same limiting argument 1/2.
example : ∑' n : ℕ, rogersDilog (term (1 / 3) (2 / 3) n) = π ^ 2 / 12 := by
  have h := rogersDilog_sanford_principal_series (a := 1 / 3) (b := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [← rogersDilog_eq_tsum_add_log_mul_log] at h
  rw [show (∑' n : ℕ, rogersDilog (term (1 / 3) (2 / 3) n)) = _ from h]
  rw [add_comm (rogersDilog (1 / 3))]
  convert endpoint_value using 3
  norm_num [min_def]

end SanfordPrincipalSeriesTest
