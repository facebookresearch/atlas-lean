/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.LocusColocalizationProbability

open MathlibExt.Biology.StatisticalGenetics.FineMapping
open Biology.StatisticalGenetics.LocusColocalization

private noncomputable def point {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    PriorWeights α where
  weight x := if x = a then 1 else 0
  weight_nonneg x := by split <;> norm_num
  sum_weight := by simp

-- One causal SNP per trait need not be one shared SNP.
example : let P := point (some false, some true)
    regionalProbability P Finset.univ = 0 ∧ locusProbability P Finset.univ = 1 := by
  simp [regionalProbability, locusProbability, snpProbability, point, Fintype.sum_bool]

-- The opposite extreme: both traits share the same SNP.
example : let P := point (some false, some false)
    regionalProbability P Finset.univ = 1 ∧ locusProbability P Finset.univ = 1 := by
  simp [regionalProbability, locusProbability, snpProbability, point, Fintype.sum_bool]

-- No molecular signal: the regional block is empty of posterior mass even with a GWAS signal.
example : let P := point ((none : Option Bool), some true)
    locusProbability P Finset.univ = 0 := by
  simp [locusProbability, point, Fintype.sum_bool]

-- A null state in the normalizer prevents a fine-mapping PIP sum from being identically one.
example (w : PriorWeights (Option Bool)) (L : Option Bool → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h₀ : 0 < w none * L none) : signalPipSum w L < 1 := by
  have hZ := h₀.trans_le (Finset.single_le_sum (s := Finset.univ)
    (fun (j : Option Bool) _ ↦ mul_nonneg (w.weight_nonneg j) (hL j)) (Finset.mem_univ none))
  rw [(signalPipSum_spec w L hL hZ).2]
  exact sub_lt_self _ (div_pos h₀ hZ)

-- With two SNPs, agnostic GWAS signal probability 2/3 and prior 1/5, enrichment in either
-- direction can move the informed probability away from the independence approximation.
example : let B := locusBayesFactor 2 (1 / 5) (2 / 3)
    conditionalSignalProbability (informedPriorOdds 1 (1 / 2) (1 / 5)) B = 5 / 6 ∧
    conditionalSignalProbability (informedPriorOdds 1 (1 / 5) (1 / 5)) B = 2 / 3 ∧
    conditionalSignalProbability (informedPriorOdds 1 (1 / 10) (1 / 5)) B = 13 / 22 := by
  norm_num [conditionalSignalProbability, informedPriorOdds, locusBayesFactor]
