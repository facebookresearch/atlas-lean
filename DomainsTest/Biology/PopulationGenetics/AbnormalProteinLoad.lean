/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.AbnormalProteinLoad
import Mathlib.Tactic.NormNum

/-! # Regression checks for the expected abnormal-protein load

Two genes with `n = (2, 3)` codons and `y = (1, 2)` functional copies: at `u = 1/2`, the load is
`2 · 1 · (4 - 1) + 3 · 2 · (8 - 1) = 48`, above the linear part `(1/2) (4 + 18) = 11`. A gene
with `y = 2` copies and `n = 1` codon has `E x = 2` at `u = 1/2`. With no copies needed, the load
is `0`, so the hypothesis of the strict statements is needed. -/

namespace DomainsTest.Biology.PopulationGenetics.AbnormalProteinLoad

open Filter Topology Set Domains.Biology.PopulationGenetics.AbnormalProteinLoad ProbabilityTheory

private def twoN : Fin 2 → ℕ := ![2, 3]

private def twoY : Fin 2 → ℕ := ![1, 2]

private theorem half_mem : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩

/-- The closed form at `u = 1/2`: `48`. -/
example : abnormalLoad twoN twoY (1 / 2) = 48 := by
  obtain ⟨-, hform, -⟩ := abnormalLoad_closed_form_and_shape twoN twoY
  rw [hform _ half_mem]
  norm_num [twoN, twoY, Fin.sum_univ_two]

/-- The linear lower bound at `u = 1/2`: `11 ≤ 48`. -/
example : (1 / 2 : ℝ) * ∑ i, (twoN i : ℝ) ^ 2 * twoY i ≤ abnormalLoad twoN twoY (1 / 2) := by
  obtain ⟨-, -, hlow, -⟩ := abnormalLoad_closed_form_and_shape twoN twoY
  exact hlow _ half_mem

/-- The mean of the number of abnormal proteins for `y = 2`, `n = 1` at `u = 1/2`: `2`. -/
example : HasSum (fun k : ℕ => (k : ℝ) * negBinomialPMF 2 ((1 - 1 / 2) ^ 1) k) 2 := by
  obtain ⟨hmean, -⟩ := abnormalLoad_closed_form_and_shape (fun _ : Fin 1 => 1) fun _ => 2
  have h := hmean _ half_mem 0
  norm_num at h ⊢
  exact h

/-- With two expressed genes the load is strictly increasing and unbounded as `u → 1⁻`. -/
example : StrictMonoOn (abnormalLoad twoN twoY) (Ioo 0 1) ∧
    Tendsto (abnormalLoad twoN twoY) (𝓝[<] 1) atTop := by
  obtain ⟨-, -, -, -, -, -, hgrow⟩ := abnormalLoad_closed_form_and_shape twoN twoY
  exact hgrow ⟨0, by norm_num [twoN], by norm_num [twoY]⟩

/-- With no functional copies needed, the load is `0` on `(0, 1)`: it is not strictly increasing. -/
example : ¬ StrictMonoOn (abnormalLoad twoN fun _ => 0) (Ioo 0 1) := by
  obtain ⟨-, hform, -⟩ := abnormalLoad_closed_form_and_shape twoN fun _ => 0
  intro h
  have := h (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num) half_mem (by norm_num)
  rw [hform _ (by norm_num), hform _ half_mem] at this
  norm_num at this

end DomainsTest.Biology.PopulationGenetics.AbnormalProteinLoad
