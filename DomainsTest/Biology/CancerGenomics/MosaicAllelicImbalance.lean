/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MosaicAllelicImbalance
import Mathlib.Tactic.NormNum

/-! Tests for the allelic imbalance of mosaic chromosomal alterations: concrete copies, B-allele
frequencies and imbalances at half and full clonality, the source's observation that a gain moves
the BAF by a third of what a loss or a copy-neutral loss of heterozygosity does in every cell, the
recovery of the cell fraction, the tie of a loss with a copy-neutral loss of heterozygosity at full
clonality, and the junk value of the gain's cell-fraction formula at `|ΔBAF| = 1/2`. -/

namespace DomainsTest.Biology.CancerGenomics.MosaicAllelicImbalance

open Set Domains.Biology.CancerGenomics.MosaicAllelicImbalance
open Domains.Biology.CancerGenomics.MosaicAllelicImbalance.MosaicEvent

/-! ### Half of the cells altered -/

/-- After a loss in half of the cells, `3/2` copies remain per cell, a third of them `B`. -/
example : totalCopies loss (1 / 2) = 3 / 2 := by
  norm_num [totalCopies, MathlibExt.Biology.CancerGenomics.Absolute.mixCopy, alteredCopiesA,
    alteredCopiesB]

example : baf loss (1 / 2) = 1 / 3 := by
  norm_num [baf, MathlibExt.Biology.CancerGenomics.Absolute.germlineAF,
    MathlibExt.Biology.CancerGenomics.Absolute.mixCopy, alteredCopiesA, alteredCopiesB]

/-- The share of `A` is then `2/3 = 1/2 + 1/6`. -/
example : copiesA loss (1 / 2) / totalCopies loss (1 / 2) = 2 / 3 := by
  norm_num [copiesA, totalCopies, MathlibExt.Biology.CancerGenomics.Absolute.mixCopy,
    alteredCopiesA, alteredCopiesB]

example : allelicImbalance loss (1 / 2) = 1 / 6 := by
  rw [(allelicImbalance_spec.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2]
  norm_num

example : allelicImbalance cnLOH (1 / 2) = 1 / 4 := by
  rw [(allelicImbalance_spec.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2]
  norm_num

example : allelicImbalance gain (1 / 2) = 1 / 10 := by
  rw [(allelicImbalance_spec.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2]
  norm_num

/-- The cell fraction `1/2` is recovered from the imbalances `1/6`, `1/4` and `1/10`. -/
example : cellFraction loss (1 / 6) = 1 / 2 := by norm_num [cellFraction]

example : cellFraction cnLOH (1 / 4) = 1 / 2 := by norm_num [cellFraction]

example : cellFraction gain (1 / 10) = 1 / 2 := by norm_num [cellFraction]

/-! ### Every cell altered -/

/-- A loss in every cell leaves a hemizygous site: the BAF is `0`. -/
example : baf loss 1 = 0 := by
  norm_num [baf, MathlibExt.Biology.CancerGenomics.Absolute.germlineAF,
    MathlibExt.Biology.CancerGenomics.Absolute.mixCopy, alteredCopiesA, alteredCopiesB]

/-- A gain in every cell gives the trisomic `AAB`, with BAF `1/3`. -/
example : baf gain 1 = 1 / 3 := by
  norm_num [baf, MathlibExt.Biology.CancerGenomics.Absolute.germlineAF,
    MathlibExt.Biology.CancerGenomics.Absolute.mixCopy, alteredCopiesA, alteredCopiesB]

/-- When every cell is altered, a gain moves the BAF by a third of what a loss or a copy-neutral
loss of heterozygosity does, `1/6` against `1/2`: the ratio Jacobs et al. (2012, Results) quote for
the magnitudes of the BAF differences of these events. -/
example : allelicImbalance gain 1 = allelicImbalance cnLOH 1 / 3 ∧
    allelicImbalance gain 1 = allelicImbalance loss 1 / 3 := by
  rw [(allelicImbalance_spec.1 1 ⟨by norm_num, le_rfl⟩).2.2.2,
    (allelicImbalance_spec.2.1 1 ⟨by norm_num, le_rfl⟩).2.2.2,
    (allelicImbalance_spec.2.2.1 1 ⟨by norm_num, le_rfl⟩).2.2.2]
  norm_num

/-- At full clonality a loss ties with a copy-neutral loss of heterozygosity, so the strict
comparison of `allelicImbalance_spec` needs `c < 1`. -/
example : allelicImbalance loss 1 = allelicImbalance cnLOH 1 := by
  rw [(allelicImbalance_spec.1 1 ⟨by norm_num, le_rfl⟩).2.2.2,
    (allelicImbalance_spec.2.1 1 ⟨by norm_num, le_rfl⟩).2.2.2]
  norm_num

/-- A loss in every cell halves the total intensity: the LRR is `-1`. -/
example : logR loss 1 = -1 := by
  have h : totalCopies loss 1 / 2 = 2⁻¹ := by
    norm_num [totalCopies, MathlibExt.Biology.CancerGenomics.Absolute.mixCopy, alteredCopiesA,
      alteredCopiesB]
  rw [logR, h, Real.logb_inv, Real.logb_self_eq_one one_lt_two]

/-! ### The theorem's clauses at concrete points -/

/-- No intensity change under copy-neutral loss of heterozygosity. -/
example : logR cnLOH (1 / 3) = 0 := allelicImbalance_spec.2.2.2.2.2.2.2.2.1 (1 / 3)

/-- A gain is less detectable than a copy-neutral loss of heterozygosity at `c = 1/2`. -/
example : allelicImbalance gain (1 / 2) < allelicImbalance cnLOH (1 / 2) :=
  allelicImbalance_spec.2.2.2.2.2.2.2.2.2.2.2.2 gain (by decide) (1 / 2)
    ⟨by norm_num, by norm_num⟩

/-! ### Junk value -/

/-- At `|ΔBAF| = 1/2`, which no gain produces, the gain's formula divides by zero and is `0`. -/
example : cellFraction gain (1 / 2) = 0 := by norm_num [cellFraction]

end DomainsTest.Biology.CancerGenomics.MosaicAllelicImbalance
