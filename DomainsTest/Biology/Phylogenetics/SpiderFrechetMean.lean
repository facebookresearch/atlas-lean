/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SpiderFrechetMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three-leg Fréchet mean cases

Derives nondegenerate three-leg corollaries with positive, uniquely critical, and strictly
negative folded expectations, using conditional radial means equal to one.

## References

* C. Shen, V. Patrangenaru and R. Moore, "A Phylogenetic Trees Analysis of SARS-CoV-2"
  (2021), Section 3, Theorem 2 and Corollary 3, https://doi.org/10.48550/arXiv.2106.06918.
* T. Hotz et al., "Sticky central limit theorems on open books", Ann. Appl. Probab. 23 (2013),
  2238–2258, Proposition 5.6 and the partly sticky CLT, https://doi.org/10.1214/12-AAP899.
-/

namespace DomainsTest.Biology.SpiderFrechetMean

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.SpiderFrechetMeanWanted
open scoped BoundedContinuousFunction ENNReal

private noncomputable def positiveWeights (a : Fin 3) : ℝ := if a = 0 then 3 / 5 else 1 / 5

private noncomputable def criticalWeights (a : Fin 3) : ℝ := if a = 0 then 1 / 2 else 1 / 4

private theorem positive_case (Q : Measure (Spider 3)) [IsProbabilityMeasure Q]
    (h_origin : Q {origin 3} = 0) (h_second : Integrable (fun x => radius x ^ 2) Q)
    (h_mass : ∀ a, Q (leg a) = ENNReal.ofReal (positiveWeights a))
    (h_mean : ∀ a, ∫ x in leg a, radius x ∂Q = positiveWeights a) :
    ∃ μ : Spider 3, ∃ mean : ℕ → (ℕ → Spider 3) → Spider 3,
      IsUniqueMinimizer (populationObjective Q) μ ∧ radius μ = 1 / 5 ∧
      (∀ n, 0 < n → ∀ ω, IsUniqueMinimizer (sampleObjective n ω) (mean n ω)) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q),
        ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → mean n ω ∈ leg (0 : Fin 3)) := by
  have hw : ∀ a, 0 ≤ positiveWeights a := by intro a; fin_cases a <;> norm_num [positiveWeights]
  have hsum : ∑ a, positiveWeights a = 1 := by norm_num [Fin.sum_univ_three, positiveWeights]
  have h := frechet_mean_clt_and_stickiness 3 (by norm_num) Q h_origin h_second
    positiveWeights (fun _ => 1) hw hsum (fun _ => by norm_num) h_mass
    (by simpa only [mul_one] using h_mean)
  obtain ⟨μ, mean, hμ, -, hs, hpos, -, -⟩ := h.2
  have hi : imbalance positiveWeights (fun _ => 1) (0 : Fin 3) = 1 / 5 := by
    norm_num [imbalance, Finset.sum_erase_eq_sub, Fin.sum_univ_three, positiveWeights]
  have hp := hpos 0 (by rw [hi]; norm_num)
  exact ⟨μ, mean, hμ, hi ▸ hp.2.1, hs, hp.2.2.1⟩

private theorem critical_case (Q : Measure (Spider 3)) [IsProbabilityMeasure Q]
    (h_origin : Q {origin 3} = 0) (h_second : Integrable (fun x => radius x ^ 2) Q)
    (h_mass : ∀ a, Q (leg a) = ENNReal.ofReal (criticalWeights a))
    (h_mean : ∀ a, ∫ x in leg a, radius x ∂Q = criticalWeights a) :
    ∃ mean : ℕ → (ℕ → Spider 3) → Spider 3,
      IsUniqueMinimizer (populationObjective Q) (origin 3) ∧
      (∀ n, 0 < n → ∀ ω, IsUniqueMinimizer (sampleObjective n ω) (mean n ω)) ∧
      0 < (∫ x, fold (0 : Fin 3) x ^ 2 ∂Q) ∧
      ((gaussianReal 0 (∫ x, fold (0 : Fin 3) x ^ 2 ∂Q).toNNReal).map (fun z => max z 0))
        {0} = (1 / 2 : ℝ≥0∞) ∧
      Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => Q)
        {ω | mean n ω = origin 3}).toReal) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hw : ∀ a, 0 ≤ criticalWeights a := by intro a; fin_cases a <;> norm_num [criticalWeights]
  have hsum : ∑ a, criticalWeights a = 1 := by norm_num [Fin.sum_univ_three, criticalWeights]
  have h := frechet_mean_clt_and_stickiness 3 (by norm_num) Q h_origin h_second
    criticalWeights (fun _ => 1) hw hsum (fun _ => by norm_num) h_mass
    (by simpa only [mul_one] using h_mean)
  obtain ⟨μ, mean, hμ, -, hs, -, hcrit, -⟩ := h.2
  have hi : imbalance criticalWeights (fun _ => 1) (0 : Fin 3) = 0 := by
    norm_num [imbalance, Finset.sum_erase_eq_sub, Fin.sum_univ_three, criticalWeights]
  have hn : ∀ b : Fin 3, b ≠ 0 → imbalance criticalWeights (fun _ => 1) b < 0 := by
    intro b hb
    fin_cases b
    · exact False.elim (hb rfl)
    · norm_num [imbalance, Finset.sum_erase_eq_sub, Fin.sum_univ_three, criticalWeights]
    · norm_num [imbalance, Finset.sum_erase_eq_sub, Fin.sum_univ_three, criticalWeights]
  have hc := hcrit 0 hi hn
  exact ⟨mean, hc.1 ▸ hμ, hs, hc.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩

private theorem sticky_case (Q : Measure (Spider 3)) [IsProbabilityMeasure Q]
    (h_origin : Q {origin 3} = 0) (h_second : Integrable (fun x => radius x ^ 2) Q)
    (h_mass : ∀ a, Q (leg a) = ENNReal.ofReal (1 / 3))
    (h_mean : ∀ a, ∫ x in leg a, radius x ∂Q = 1 / 3) :
    ∃ mean : ℕ → (ℕ → Spider 3) → Spider 3,
      IsUniqueMinimizer (populationObjective Q) (origin 3) ∧
      (∀ n, 0 < n → ∀ ω, IsUniqueMinimizer (sampleObjective n ω) (mean n ω)) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q),
        ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → mean n ω = origin 3) ∧
      ∀ f : ℝ →ᵇ ℝ,
        Tendsto (fun n : ℕ => ∫ ω,
          f (Real.sqrt n * intrinsicDist (mean n ω) (origin 3))
            ∂(Measure.infinitePi fun _ : ℕ => Q)) atTop (𝓝 (f 0)) := by
  have h := frechet_mean_clt_and_stickiness 3 (by norm_num) Q h_origin h_second
    (fun _ => 1 / 3) (fun _ => 1) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_three]) (fun _ => by norm_num) h_mass
    (by simpa only [mul_one] using h_mean)
  obtain ⟨μ, mean, hμ, -, hs, -, -, hsticky⟩ := h.2
  have hn : ∀ a : Fin 3, imbalance (fun _ => 1 / 3) (fun _ => 1) a < 0 := by
    intro a
    fin_cases a <;> norm_num [imbalance, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
  have ht := hsticky hn
  exact ⟨mean, ht.1 ▸ hμ, hs, ht.2.1, ht.1 ▸ ht.2.2.2⟩

end DomainsTest.Biology.SpiderFrechetMean
