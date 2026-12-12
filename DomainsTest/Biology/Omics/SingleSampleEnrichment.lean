/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SingleSampleEnrichment
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the single-sample gene-set enrichment score

Four genes `0, 1, 2, 3` with the ranks `1, 2, 3, 4` and signatures of two of them, and two
examples with ranks outside `{1, …, N}`.
-/

open Finset Domains.Biology.Omics.SingleSampleEnrichment

namespace DomainsTest.Biology.Omics.SingleSampleEnrichment

/-- The ranks `1, 2, 3, 4` of the genes `0, 1, 2, 3`. -/
private abbrev r₀ : Fin 4 → ℕ := ![1, 2, 3, 4]

private theorem hr₀ : ∀ i, r₀ i ∈ Icc 1 (Fintype.card (Fin 4)) := by decide

/-- The score of a signature of `Fin 4` under the ranks `r`, computed from the definition. -/
private theorem score_eq (r : Fin 4 → ℕ) (S : Finset (Fin 4)) :
    enrichmentScore r S = ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      ((#{i ∈ S | r i ≤ k} : ℝ) / #S - (#{i ∈ Sᶜ | r i ≤ k} : ℝ) / #Sᶜ) := by
  rw [enrichmentScore, Fintype.card_fin, show Icc 1 4 = {1, 2, 3, 4} by decide]

/-- Non-vacuity: a signature at the top of the rank list, the genes `0` and `1` of ranks `1` and
`2`, has the score `2`, which is positive, as its mean rank `3 / 2` is smaller than the mean rank
`7 / 2` of the other genes. -/
example : enrichmentScore r₀ {0, 1} = 2 ∧ 0 < enrichmentScore r₀ {0, 1} := by
  have hc : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  refine ⟨?_, (enrichmentScore_spec hr₀ (S := {0, 1}) (by decide) (by decide)).2.2.1.2 ?_⟩
  · rw [score_eq, hc]
    simp [Finset.filter_insert, Finset.filter_singleton]
    norm_num
  · rw [hc]
    norm_num

/-- The distribution functions of the top signature `{0, 1}` are nondecreasing and end at `1`. -/
example : Monotone (fun k : ℕ ↦ (#{i ∈ ({0, 1} : Finset (Fin 4)) | r₀ i ≤ k} : ℝ) / 2) ∧
    (#{i ∈ ({0, 1} : Finset (Fin 4)) | r₀ i ≤ 4} : ℝ) / 2 = 1 := by
  have h := enrichmentScore_spec hr₀ (S := {0, 1}) (by decide) (by decide)
  exact ⟨h.1.1, h.2.1.2.2.1⟩

/-- A signature at the bottom of the rank list, the genes `2` and `3`, has the score `-2`, which
is negative, as its mean rank `7 / 2` is larger than the mean rank `3 / 2` of the other genes. -/
example : enrichmentScore r₀ {2, 3} = -2 ∧ enrichmentScore r₀ {2, 3} < 0 := by
  have hc : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
  refine ⟨?_, (enrichmentScore_spec hr₀ (S := {2, 3}) (by decide) (by decide)).2.2.2.2 ?_⟩
  · rw [score_eq, hc]
    simp [Finset.filter_insert, Finset.filter_singleton]
    norm_num
  · rw [hc]
    norm_num

/-- A signature whose mean rank `5 / 2` is that of the other genes, the genes `0` and `3`, has the
score `0`: it is neither positive nor negative. -/
example : enrichmentScore r₀ {0, 3} = 0 := by
  have hc : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  rw [score_eq, hc]
  simp [Finset.filter_insert, Finset.filter_singleton]
  norm_num

/-- The ranks must lie in `{1, …, N}`: with the ranks `0` and `1` of two genes, the signature `{0}`
has the mean rank `0`, smaller than the rank `1` of the other gene, but its score is `0`, not
positive. -/
example : enrichmentScore ![0, 1] ({0} : Finset (Fin 2)) = 0 := by
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  simp only [enrichmentScore, hc, Fintype.card_fin]
  rw [show Icc 1 2 = {1, 2} by decide]
  simp [Finset.filter_singleton]
  norm_num

/-- With the ranks `1, 2, 3, 10`, outside `{1, …, 4}`, the distribution function of the genes
outside `{0, 1}` ends at `1 / 2`, not `1`. -/
example : (#{i ∈ ({0, 1} : Finset (Fin 4))ᶜ | ![1, 2, 3, 10] i ≤ 4} : ℝ) /
    #({0, 1} : Finset (Fin 4))ᶜ = 1 / 2 := by
  have hc : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  rw [hc]
  simp [Finset.filter_insert, Finset.filter_singleton]

end DomainsTest.Biology.Omics.SingleSampleEnrichment
