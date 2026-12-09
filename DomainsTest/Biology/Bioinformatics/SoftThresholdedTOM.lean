/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.SoftThresholdedTOM
import Mathlib.Data.Fin.VecNotation

/-!
# Four genes, one indirect connection and one isolated gene

The first two expression profiles have different means and zero Pearson correlation.
The third has negative correlation with the first and positive correlation with the second.
The fourth has zero correlation with each of the other three.
-/

@[expose] public section

set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.SoftThresholdedTOM

open WeightedTopologicalOverlap Domains.Biology.Bioinformatics.SoftThresholdedTOM
open MathlibExt.Probability.Statistics.PCA (center colMean)

noncomputable section

private def genes : Fin 4 → Profile 2 := ![
  ⟨![3, 1, 3, 1], 0, 1, by norm_num⟩,
  ⟨![0, 0, 2, 2], 0, 2, by norm_num⟩,
  ⟨![0, 2, 4, 6], 0, 1, by norm_num⟩,
  ⟨![1, -1, -1, 1], 0, 1, by norm_num⟩]

private theorem weights :
    adjacency genes 2 0 1 = 0 ∧ adjacency genes 2 0 2 = 1 / 5 ∧
    adjacency genes 2 1 2 = 4 / 5 ∧ adjacency genes 2 0 3 = 0 ∧ adjacency genes 2 1 3 = 0 := by
  norm_num [adjacency, genes, Profile.pearson, Profile.centered, center, colMean,
    Fin.sum_univ_succ, Real.rpow_two, div_pow, sq_abs, Real.sq_sqrt]

-- The smaller connectivity is 1/5, not 4/5. Only gene 2 contributes to the overlap.
example : overlap (adjacency genes 2) 0 1 = 2 / 15 ∧ tomDissimilarity genes 2 0 1 = 13 / 15 := by
  obtain ⟨h01, h02, h12, h03, h13⟩ := weights
  have hw := adjacency_isWeightMatrix genes (β := 2) (by norm_num)
  have h : overlap (adjacency genes 2) 0 1 = 2 / 15 := by
    rw [(genePairTOM_formula genes (by norm_num : (1 : ℝ) ≤ 2) (by decide : (0 : Fin 4) ≠ 1)).1]
    norm_num [Finset.sum_filter, connectivity, Fin.sum_univ_succ, hw.diag, h01, h02,
      h12, h03, h13, hw.symm.apply (0 : Fin 4) 1, hw.symm.apply (1 : Fin 4) 2,
      hw.symm.apply (1 : Fin 4) 3]
  exact ⟨h, by norm_num [tomDissimilarity, h]⟩

private theorem uncorrelatedWithFourth (u : Fin 4) (hu : u ≠ 3) :
    (genes u).pearson (genes 3) = 0 := by
  fin_cases u <;> norm_num [genes, Profile.pearson, Profile.centered, center, colMean,
    Fin.sum_univ_succ] at *

-- Maximal dissimilarity to the isolated gene persists even at nonintegral model powers.
example (β : ℝ) (hβ : 1 ≤ β) : tomDissimilarity genes β 0 3 = 1 := by
  apply (tomDissimilarity_spec genes hβ (by decide : (0 : Fin 4) ≠ 3)).2.mpr
  refine ⟨uncorrelatedWithFourth 0 (by decide), ?_⟩
  rintro ⟨u, _, _, hu, hcorr⟩
  exact hcorr (uncorrelatedWithFourth u hu)

-- Gene 1 meets the 3/4 cutoff at power two, so it also meets it at power 3/2.
example : ∃ j : Fin 4, 1 ≠ j ∧ 3 / 4 ≤ adjacency genes (3 / 2) 1 j := by
  have h : (1 : Fin 4) ∈ {i : Fin 4 | ∃ j, i ≠ j ∧ 3 / 4 ≤ adjacency genes 2 i j} :=
    ⟨2, by decide, by rw [weights.2.2.1]; norm_num⟩
  exact genesAboveCutoff_subset genes _ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num) h

-- Raising the power squares the weak-to-strong ratio, rather than dropping the weaker edge.
example : adjacency genes 2 0 2 / adjacency genes 2 1 2 = 1 / 4 ∧
    adjacency genes 4 0 2 / adjacency genes 4 1 2 = 1 / 16 := by
  have double (i j : Fin 4) (hij : i ≠ j) :
      adjacency genes 4 i j = (adjacency genes 2 i j) ^ 2 := by
    simp only [adjacency, Matrix.of_apply, ite_eq_right hij]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
  obtain ⟨_, h02, h12, _⟩ := weights
  rw [double 0 2 (by decide), double 1 2 (by decide), h02, h12]
  norm_num

end

end DomainsTest.Biology.Bioinformatics.SoftThresholdedTOM
