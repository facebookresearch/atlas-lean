/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti
import Mathlib.Tactic.NormNum

/-!
# Tests for limiting pitchfork variance under Ford's alpha model

This module exercises `ford_alpha_pitchfork_variance_strictAnti` on non-degenerate
instances: strict decrease between interior points `1 / 4 < 3 / 4`, the endpoint
values at `0` and `1`, and the corollary that the midpoint value lies strictly
between them.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (iii).
-/

namespace DomainsTest.Biology.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti

open Domains.Biology.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti
open Domains.Biology.Phylogenetics.FordAlphaModel

private lemma mem_quarter : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · norm_num
  · norm_num
private lemma mem_three_quarter : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · norm_num
  · norm_num
private lemma mem_half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · norm_num
  · norm_num
private lemma mem_zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_refl 0
  · norm_num
private lemma mem_one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · norm_num
  · exact le_refl 1

theorem interior_strictAnti : fordTauSq (3 / 4 : ℝ) < fordTauSq (1 / 4 : ℝ) := by
  have h := ford_alpha_pitchfork_variance_strictAnti.1
  apply h mem_quarter mem_three_quarter
  norm_num
theorem endpoint_zero : fordTauSq (0 : ℝ) = 23 / 420 :=
  ford_alpha_pitchfork_variance_strictAnti.2.1
theorem endpoint_one : fordTauSq (1 : ℝ) = 0 :=
  ford_alpha_pitchfork_variance_strictAnti.2.2
theorem midpoint_between : 0 < fordTauSq (1 / 2 : ℝ) ∧ fordTauSq (1 / 2 : ℝ) < 23 / 420 := by
  have hanti := ford_alpha_pitchfork_variance_strictAnti.1
  have h0 := ford_alpha_pitchfork_variance_strictAnti.2.1
  have h1 := ford_alpha_pitchfork_variance_strictAnti.2.2
  have hlt1 : fordTauSq (1 / 2 : ℝ) < fordTauSq (0 : ℝ) := by
    apply hanti mem_zero mem_half
    norm_num
  have hlt2 : fordTauSq (1 : ℝ) < fordTauSq (1 / 2 : ℝ) := by
    apply hanti mem_half mem_one
    norm_num
  rw [h0] at hlt1
  rw [h1] at hlt2
  exact ⟨hlt2, hlt1⟩

end DomainsTest.Biology.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti
