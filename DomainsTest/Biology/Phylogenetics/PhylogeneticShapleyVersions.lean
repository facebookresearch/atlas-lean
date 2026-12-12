/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.PhylogeneticShapleyVersions
import Mathlib.Tactic.NormNum

/-! # Tests for versions of the phylogenetic Shapley value

Positive parameter instances and simultaneous arbitrarily large and small differences.

Source: Kristina Wicke and Mareike Fischer, "Comparing the rankings obtained from two
biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal of
Theoretical Biology 430 (2017), 207–214, https://doi.org/10.1016/j.jtbi.2017.07.010;
https://arxiv.org/abs/1507.08620v4, Definitions 1, 3, 4, 5 and the Remark after Example 5
(Figure 2).
-/

namespace DomainsTest.Biology.Phylogenetics.PhylogeneticShapleyVersions

open Cslib.Bioinformatics.Phylogenetics
open WantedExt.Biology.PhylogeneticShapleyVersionsWanted
open scoped Topology

private theorem positive_parameters : ∃ (T : ℝ → BranchLengthTree (Fin 4)) (A : Fin 4),
    (WellFormed (T 1) ∧ (T 1).LengthsPos ∧
      rootedShapley (T 1) A - modifiedRootedShapley (T 1) A = 1 / 2 ∧
      unrootedShapley (T 1) A - modifiedRootedShapley (T 1) A = 1 / 2) ∧
    (WellFormed (T (1 / 2)) ∧ (T (1 / 2)).LengthsPos ∧
      rootedShapley (T (1 / 2)) A - modifiedRootedShapley (T (1 / 2)) A = 5 / 8 ∧
      unrootedShapley (T (1 / 2)) A - modifiedRootedShapley (T (1 / 2)) A = 1 / 4) := by
  obtain ⟨T, A, hs, _, _⟩ := exists_four_taxon_shapley_versions_family
  refine ⟨T, A, ?_, ?_⟩
  · have h := hs 1 (by norm_num)
    norm_num at h
    exact h
  · have h := hs (1 / 2) (by norm_num)
    norm_num at h
    exact h

private theorem simultaneous_gaps : ∃ (T : ℝ → BranchLengthTree (Fin 4)) (A : Fin 4),
    ∀ (M δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      WellFormed (T ε) ∧ (T ε).LengthsPos ∧
      M < rootedShapley (T ε) A - modifiedRootedShapley (T ε) A ∧
      |unrootedShapley (T ε) A - modifiedRootedShapley (T ε) A| < δ := by
  obtain ⟨T, A, hs, htop, hzero⟩ := exists_four_taxon_shapley_versions_family
  refine ⟨T, A, ?_⟩
  intro M δ hδ
  have hlarge := htop.eventually (Filter.eventually_gt_atTop M)
  have hsmall := hzero.eventually (Metric.ball_mem_nhds 0 hδ)
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hl, hh⟩ := (hpos.and (hlarge.and hsmall)).exists
  refine ⟨ε, hε, (hs ε hε).1, (hs ε hε).2.1, hl, ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh

end DomainsTest.Biology.Phylogenetics.PhylogeneticShapleyVersions
