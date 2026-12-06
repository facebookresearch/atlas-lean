/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MutualExclusivityRowProbabilityMapFderivInjectiveAe
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests of generic local identifiability

These tests derive the existence of interior parameters with an injective derivative
for four genes, and of one interior parameter point valid simultaneously for every
number of genes at least four. The parameter box has positive Lebesgue measure.

## References

* E. Szczurek and N. Beerenwinkel, *Modeling mutual exclusivity of cancer mutations*, PLoS
  Computational Biology 10 (2014), e1003503, <https://doi.org/10.1371/journal.pcbi.1003503>,
  Results ("Modeling and testing for mutual exclusivity", Proposition 1) and Text S1
  ("Identifiability of the mutual exclusivity model").
-/

open MeasureTheory
open Domains.Biology.CancerGenomics.MutualExclusivity
open Domains.Biology.CancerGenomics.MutualExclusivityRowProbabilityMapFderivInjectiveAe

namespace DomainsTest.Biology.CancerGenomics.MutualExclusivityRowProbabilityMapFderivInjectiveAe

private theorem four_genes : ∃ θ : Fin 4 → ℝ, (∀ j, θ j ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) ∧
    Function.Injective (fderiv ℝ (rowProbabilityMap 4) θ) := by
  have hm : volume (Set.pi Set.univ (fun _ : Fin 4 => Set.Ioo (1 / 4 : ℝ) (3 / 4))) ≠ 0 := by
    rw [Real.volume_pi_Ioo]
    norm_num
  obtain ⟨θ, hθ, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_restrict_of_ae (rowProbabilityMap_fderiv_injective_ae 4 (by decide)))
  have hi : ∀ j, θ j ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by simpa using hθ
  refine ⟨θ, hi, h (fun j => ?_)⟩
  exact ⟨lt_trans (by norm_num) (hi j).1, lt_trans (hi j).2 (by norm_num)⟩

private theorem common_interior_parameters :
    ∃ θ : Fin 4 → ℝ, (∀ j, θ j ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) ∧
      ∀ n : ℕ, 4 ≤ n → Function.Injective (fderiv ℝ (rowProbabilityMap n) θ) := by
  have ha : ∀ᵐ θ ∂(volume : Measure (Fin 4 → ℝ)), ∀ n : ℕ, 4 ≤ n →
      (∀ j, θ j ∈ Set.Ioo (0 : ℝ) 1) → Function.Injective (fderiv ℝ (rowProbabilityMap n) θ) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 4 ≤ n
    · filter_upwards [rowProbabilityMap_fderiv_injective_ae n hn] with θ h
      exact fun _ => h
    · exact Filter.Eventually.of_forall (fun _ hn' => (hn hn').elim)
  have hm : volume (Set.pi Set.univ (fun _ : Fin 4 => Set.Ioo (1 / 4 : ℝ) (3 / 4))) ≠ 0 := by
    rw [Real.volume_pi_Ioo]
    norm_num
  obtain ⟨θ, hθ, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae ha)
  have hi : ∀ j, θ j ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by simpa using hθ
  refine ⟨θ, hi, fun n hn => h n hn (fun j => ?_)⟩
  exact ⟨lt_trans (by norm_num) (hi j).1, lt_trans (hi j).2 (by norm_num)⟩

end DomainsTest.Biology.CancerGenomics.MutualExclusivityRowProbabilityMapFderivInjectiveAe
