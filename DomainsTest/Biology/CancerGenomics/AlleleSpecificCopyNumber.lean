/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.AlleleSpecificCopyNumber
import Mathlib.Tactic.NormNum

/-! # Regression checks for allele-specific copy number from logR and BAF

Concrete sites at purity `1/2` and ploidy `2`, where the sample's average copy number is
`2 (1 - 1/2) + (1/2) 2 = 2`, and the pure-tumour boundary `ρ = 1`. -/

namespace DomainsTest.Biology.CancerGenomics.AlleleSpecificCopyNumber

open MathlibExt.Biology.CancerGenomics.Absolute
open Domains.Biology.CancerGenomics.AlleleSpecificCopyNumber

/-! ### Copy-neutral loss of heterozygosity, `(n₁, n₂) = (2, 0)` -/

/-- The total copy number is that of a diploid locus, so `2 ^ logR = 1` and `logR = 0`. -/
example : copyRatio (1 / 2) 2 ((2 : ℕ) + (0 : ℕ)) = (2 : ℝ) ^ (0 : ℝ) := by
  norm_num [copyRatio, mixCopy]

/-- Allele 1 gives `(1/2 · 2 + 1/2) / 2 = 3/4` of the reads. -/
example : germlineAF (1 / 2) ((2 : ℕ) + (0 : ℕ)) (2 : ℕ) = 3 / 4 := by
  norm_num [germlineAF, mixCopy]

/-- At `logR = 0` and `BAF = 3/4` the formulas return `n₁ = 2`, `n₂ = 0` and `n₁ + n₂ = 2`. -/
example :
    (1 / 2 - 1 + 3 / 4 * 2 ^ (0 : ℝ) * (2 * (1 - 1 / 2) + 1 / 2 * 2)) / (1 / 2) = (2 : ℝ) ∧
      (1 / 2 - 1 - (3 / 4 - 1) * 2 ^ (0 : ℝ) * (2 * (1 - 1 / 2) + 1 / 2 * 2)) / (1 / 2) =
        (0 : ℝ) ∧
      (2 ^ (0 : ℝ) * (2 * (1 - 1 / 2) + 1 / 2 * 2) - 2 * (1 - 1 / 2)) / (1 / 2) = (2 : ℝ) := by
  obtain ⟨h₁, h₂, h₃⟩ :=
    (alleleCopyNumber_of_logR_baf (ρ := 1 / 2) (ψ := 2) (by norm_num) (by norm_num)
      (by norm_num)).2.2 2 0 0 (3 / 4) (by norm_num [mixCopy])
      (by norm_num [copyRatio, mixCopy]) (by norm_num [germlineAF, mixCopy])
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₁]; norm_num
  · rw [← h₂]; norm_num
  · rw [← h₃]; norm_num

/-! ### logR alone does not determine the alleles -/

/-- `(2, 0)` and `(1, 1)` have the same total copy number, hence the same logR, but different
BAF, `3/4` and `1/2`. -/
example :
    copyRatio (1 / 2) 2 ((2 : ℕ) + (0 : ℕ)) = copyRatio (1 / 2) 2 ((1 : ℕ) + (1 : ℕ)) ∧
      germlineAF (1 / 2) ((2 : ℕ) + (0 : ℕ)) (2 : ℕ) ≠
        germlineAF (1 / 2) ((1 : ℕ) + (1 : ℕ)) (1 : ℕ) := by
  norm_num [copyRatio, germlineAF, mixCopy]

/-- The injectivity clause separates them. -/
example : (fun n : ℕ × ℕ =>
      (Real.logb 2 (copyRatio (1 / 2) 2 (n.1 + n.2)), germlineAF (1 / 2) (n.1 + n.2) n.1)) (2, 0) ≠
    (fun n : ℕ × ℕ =>
      (Real.logb 2 (copyRatio (1 / 2) 2 (n.1 + n.2)), germlineAF (1 / 2) (n.1 + n.2) n.1)) (1, 1) :=
  (alleleCopyNumber_of_logR_baf (by norm_num) (by norm_num) (by norm_num)).2.1.ne
    (by norm_num [mixCopy]) (by norm_num [mixCopy]) (by simp)

/-! ### The domain of the positivity assumption -/

/-- In an impure sample a homozygous deletion still has positive total copy number, from the
normal cells. -/
example : 0 < mixCopy (1 / 2) ((0 : ℕ) + (0 : ℕ)) :=
  ((alleleCopyNumber_of_logR_baf (ψ := 2) (by norm_num) (by norm_num) (by norm_num)).1 0 0).2
    (Or.inl (by norm_num))

/-- In a pure tumour (`ρ = 1`) the case `n₁ = n₂ = 0` is excluded. -/
example : ¬ 0 < mixCopy 1 ((0 : ℕ) + (0 : ℕ)) := by
  rw [(alleleCopyNumber_of_logR_baf (ψ := 2) (by norm_num) le_rfl (by norm_num)).1 0 0]
  simp

/-- At that excluded site the copy ratio is `0`, so no real `logR` has `2 ^ logR` equal to it
(`logR = -∞`). -/
example (logR : ℝ) : (2 : ℝ) ^ logR ≠ copyRatio 1 2 ((0 : ℕ) + (0 : ℕ)) := by
  have h : copyRatio 1 2 ((0 : ℕ) + (0 : ℕ)) = 0 := by norm_num [copyRatio, mixCopy]
  rw [h]
  exact (Real.rpow_pos_of_pos two_pos logR).ne'

/-- There the BAF is the junk value `0 / 0 = 0`. -/
example : germlineAF 1 ((0 : ℕ) + (0 : ℕ)) (0 : ℕ) = 0 := by
  norm_num [germlineAF, mixCopy]

/-- One remaining copy in a pure tumour is in the domain. -/
example : 0 < mixCopy 1 ((1 : ℕ) + (0 : ℕ)) :=
  ((alleleCopyNumber_of_logR_baf (ψ := 2) (by norm_num) le_rfl (by norm_num)).1 1 0).2
    (Or.inr (by simp))

end DomainsTest.Biology.CancerGenomics.AlleleSpecificCopyNumber
