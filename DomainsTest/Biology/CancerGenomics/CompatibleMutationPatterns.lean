/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CompatibleMutationPatterns

/-!
# Three-sample mutation patterns

The three two-sample patterns form a triangle; the other five vertices are isolated.
With triangle weights `5, 3, 2` and weight `1` on each isolate, the best family keeps
all isolates and the weight-five vertex. The cheapest cover deletes the other two vertices.
-/

open Domains.Biology.CancerGenomics.CompatibleMutationPatterns
open Finset

namespace DomainsTest.Biology.CancerGenomics.CompatibleMutationPatterns

private abbrev Pattern := Finset (Fin 3)
private def ab : Pattern := {0, 1}
private def ac : Pattern := {0, 2}
private def bc : Pattern := {1, 2}

example : (incompatGraph (Fin 3)).Adj ab bc := by decide
example : (incompatGraph (Fin 3)).Adj ab ac := by decide
example : (incompatGraph (Fin 3)).Adj ac bc := by decide
example : Compatible ({1} : Pattern) ab ∧ Compatible ({2} : Pattern) ab := by decide

-- The tumour patterns alone cover the three taxa. Unrooted splits would miss this conflict.
example : Cslib.Bioinformatics.Phylogenetics.Splits.Compatible ab bc := by
  exact Or.inr (Or.inr (Or.inr (by decide)))

private def presence (s : Fin 3) : ℚ := if s = 0 then 1 / 2 else if s = 1 then 2 / 3 else 3 / 4

example : Fintype.card Pattern = 8 := by decide
private theorem probability_ab : patternLikelihood presence ab = 1 / 12 := by decide +kernel
private theorem probability_bc : patternLikelihood presence bc = 1 / 4 := by decide +kernel
private theorem probability_empty : patternLikelihood presence ∅ = 1 / 24 := by decide +kernel
private theorem probability_total : (∑ v : Pattern, patternLikelihood presence v) = 1 := by
  decide +kernel

-- Deterministic presence calls put the product at the singular endpoint of the logarithm.
private theorem certain_pattern :
    noVariantProbability (fun (_ : Unit) (_ : Fin 3) => (1 : ℚ)) univ = 0 := by decide +kernel

-- Two independent variants support the same pattern with probabilities 1/4 and 1/2.
private noncomputable def calls (μ : Bool) (_ : Fin 1) : ℝ := if μ then 1 / 4 else 1 / 2

private theorem calls_likelihood (μ : Bool) : patternLikelihood (calls μ) univ = calls μ 0 := by
  rw [patternLikelihood, Finset.compl_univ, Finset.prod_empty, mul_one, Fin.prod_univ_one]

private theorem two_variant_raw : rawReliability calls univ = -Real.log (3 / 8) := by
  simp only [rawReliability, noVariantProbability, Fintype.prod_bool, calls_likelihood]
  norm_num [calls]

private theorem two_variant_weight : reliabilityWeight calls univ = -Real.log (3 / 8) / 2 := by
  rw [reliabilityWeight, two_variant_raw]
  norm_num

-- Empty variant sets and certain calls get zero under the total real conventions.
private theorem empty_variants (p : Fin 0 → Fin 1 → ℝ) (v : Finset (Fin 1)) :
    reliabilityWeight p v = 0 := by
  simp [reliabilityWeight]

private theorem certain_weight :
    reliabilityWeight (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) univ = 0 := by
  rw [reliabilityWeight, rawReliability, noVariantProbability, Fintype.prod_unique,
    patternLikelihood, Finset.compl_univ, Finset.prod_empty, Finset.prod_const_one]
  simp

-- The extra normal leaf eliminates the apparent split compatibility of `ab` and `bc` above.
private theorem overlapping_patterns_have_no_tree :
    ¬ ∃ T, Cslib.Bioinformatics.Phylogenetics.Splits.IsPerfectPhylogeny T
      (patternMatrix {ab, bc}) := by
  rw [exists_perfectPhylogeny_iff_compatible]
  decide +kernel

-- With one tumour sample every pattern is compatible, including the empty and full patterns.
-- The optimal cover is empty, so its complement both admits a tree and retains all the weight.
private theorem optimal_family_has_tree :
    (∃ T, Cslib.Bioinformatics.Phylogenetics.Splits.IsPerfectPhylogeny T
      (patternMatrix (univ : Finset (Finset (Fin 1))))) ∧
    (∑ v : Finset (Fin 1), reliabilityWeight calls v) =
      maxCompatibleWeight (reliabilityWeight calls) := by
  have hp (μ : Bool) (s : Fin 1) : calls μ s ∈ Set.Icc 0 1 := by
    cases μ <;> norm_num [calls, Set.mem_Icc]
  apply (perfectPhylogeny_vertexCover_duality calls hp univ).2.2.2.2.mpr
  rw [compl_univ, sum_empty]
  refine ⟨by decide, le_antisymm ?_ ?_⟩
  · apply Finset.le_inf'
    intro C _
    exact Finset.sum_nonneg fun v _ => reliabilityWeight_nonneg hp v
  · exact (Finset.inf'_le (fun C => ∑ v ∈ C, reliabilityWeight calls v)
      (show ∅ ∈ vertexCovers (Fin 1) by decide)).trans_eq (Finset.sum_empty)

private def weight (v : Pattern) : ℤ :=
  if v = ab then 5 else if v = ac then 3 else if v = bc then 2 else 1

private def deleted : Finset Pattern := {ac, bc}

example : deleted ∈ vertexCovers (Fin 3) := by decide
example : ({bc} : Finset Pattern) ∉ vertexCovers (Fin 3) := by decide
example : deletedᶜ ∈ compatibleFamilies (Fin 3) := by decide
example : (∑ v ∈ deleted, weight v) = 5 := by decide
example : (∑ v : Pattern, weight v) = 15 := by decide

private theorem weight_nonneg (v : Pattern) : 0 ≤ weight v := by
  unfold weight
  split_ifs <;> decide

-- A cover pays five for `ab`, or it must buy both `ac` and `bc` to cover the two edges from `ab`.
private theorem minimum_cost : minCoverWeight weight = 5 := by
  apply le_antisymm
  · have h := Finset.inf'_le (fun C => ∑ v ∈ C, weight v)
      (show deleted ∈ vertexCovers (Fin 3) by decide)
    exact h.trans_eq (by decide)
  · apply Finset.le_inf'
    intro C hC
    have cover := ((incompatGraph (Fin 3)).mem_vertexCoverFinsets).mp hC
    by_cases ha : ab ∈ C
    · exact (show (5 : ℤ) = weight ab by decide) ▸ single_le_sum (fun v _ => weight_nonneg v) ha
    · have hc : ac ∈ C := (cover (show (incompatGraph (Fin 3)).Adj ab ac by decide)).resolve_left ha
      have hb : bc ∈ C := (cover (show (incompatGraph (Fin 3)).Adj ab bc by decide)).resolve_left ha
      have sub : deleted ⊆ C := Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hb)
      calc (5 : ℤ) = ∑ v ∈ deleted, weight v := by decide
           _ ≤ ∑ v ∈ C, weight v := sum_le_sum_of_subset_of_nonneg sub fun v _ _ => weight_nonneg v

private theorem maximum_retained : maxCompatibleWeight weight = 10 := by
  rw [maxCompatibleWeight_eq_total_sub_minCoverWeight, minimum_cost]
  decide

private theorem optimal_witness : deletedᶜ ∈ compatibleFamilies (Fin 3) ∧
    ∑ v ∈ deletedᶜ, weight v = maxCompatibleWeight weight := by
  rw [optimal_iff_compl_optimal, compl_compl, minimum_cost]
  decide

end DomainsTest.Biology.CancerGenomics.CompatibleMutationPatterns
