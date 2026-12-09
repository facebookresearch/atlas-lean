/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.PreExistingResistantCells

/-!
# Detection-time checks for pre-existing resistance in a growing tumour
-/

@[expose] public section

set_option autoImplicit false
-- Enable the standard linters here as well as in the model module.
set_option linter.mathlibStandardSet true

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.PreexistingResistance
open Domains.Biology.Bioinformatics.PreExistingResistantCells

-- At the founder, the sensitive mean is one and no clone has had time to grow.
example : (∫ ω, (sensitiveCount 2 1 0 0 ω : ℝ) ∂modelLaw) = 1 ∧
    firstOrderBurden 2 1 (1 / 100) 0 = 0 := by
  simpa using And.intro
    (firstOrderBurden_at_detection (b := 2) (d := 1) (M := 1) (by norm_num) (by norm_num)
      le_rfl (1 / 100)).1
    (firstOrderBurden_at_detection (b := 2) (d := 1) (M := 1) (by norm_num) (by norm_num)
      le_rfl (1 / 100)).2.1

-- No cell death: the first-order burden at mean size four is u M log M.
example : firstOrderBurden 2 0 (1 / 100) (Real.log 4 / 2) = Real.log 4 / 25 := by
  have h := (firstOrderBurden_at_detection (b := 2) (d := 0) (M := 4) (by norm_num)
    (by norm_num) (by norm_num) (1 / 100)).2.2
  norm_num at h ⊢
  linarith

-- At the same size and division rate, death at rate one doubles the burden.
example : firstOrderBurden 2 1 (1 / 100) (Real.log 4) = Real.log 4 / 25 * 2 := by
  have h := (firstOrderBurden_at_detection (b := 2) (d := 1) (M := 4) (by norm_num)
    (by norm_num) (by norm_num) (1 / 100)).2.2
  norm_num at h ⊢
  linarith

-- With no deaths the threshold is exactly exp 1; equality does not mean strictly larger.
example : ¬ ((1 / 100 : ℝ) * Real.exp 1 < firstOrderBurden 1 0 (1 / 100) 1) := by
  have hM : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  simpa using (naive_lt_firstOrderBurden_iff (b := 1) (d := 0) (u := 1 / 100)
    (by norm_num) (by norm_num) hM (by norm_num)).not.mpr (by simp)

-- At M = exp 2 and a death-to-division ratio of one half, the exact-to-naive limit is four.
example : Tendsto (fun u : ℝ ↦ (∫ ω, (resistantCount 2 1 u 2 ω : ℝ) ∂modelLaw) /
    (u * Real.exp 2)) (𝓝[>] 0) (𝓝 4) := by
  have hM : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  convert tendsto_resistantCount_div_naive (b := 2) (d := 1) (by norm_num) (by norm_num) hM
    using 1 <;> norm_num
