/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.CovariancePlasticity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for covariance plasticity with two distinct positive eigenvalues

The covariance is `diag(2, 1)` and the physical time constant is `3`. Initial weights
`(2, 1)` and `(-2, 1)` select different limits. The local estimates give exponential
bounds for perturbations of each equilibrium.

## Main results

* `DomainsTest.Biology.Neuroscience.CovariancePlasticity.diagonal_top` verifies the simple top
  eigenvector.
* `DomainsTest.Biology.Neuroscience.CovariancePlasticity.positive_projection` tests convergence to
  `(1, 0)`.
* `DomainsTest.Biology.Neuroscience.CovariancePlasticity.negative_projection` tests convergence to
  `(-1, 0)`.
* `DomainsTest.Biology.Neuroscience.CovariancePlasticity.perturbation_decay` tests both local
  estimates.

Sources: T. J. Sejnowski, "Storing covariance with nonlinearly interacting neurons",
J. Math. Biol. 4 (1977), 303–321, https://doi.org/10.1007/BF00275079;
E. Oja, "A simplified neuron model as a principal component analyzer",
J. Math. Biol. 15 (1982), 267–273, https://doi.org/10.1007/BF00275687;
P. Dayan and L. F. Abbott, Theoretical Neuroscience (2001), Ch. 8, §8.2,
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/.
-/

namespace DomainsTest.Biology.Neuroscience.CovariancePlasticity

open MeasureTheory Matrix Filter Topology
open WantedExt.Biology.CovariancePlasticityWanted
open WantedExt.Biology.Neuroscience.OjaRuleWanted (IsTopEigenvector)

private theorem diagonal_top : IsTopEigenvector !![2, 0; 0, 1] 2 ![1, 0] where
  pos := by norm_num
  mulVec_eq := by ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  unit := by norm_num [dotProduct, Fin.sum_univ_two]
  simple v hv := by
    have h1 := congrFun hv 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h1
    have hz : v 1 = 0 := by linarith
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [hz]
  le η v hne hv := by
    have h0 : 2 * v 0 = η * v 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have h1 : v 1 = η * v 1 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    by_cases hz : v 0 = 0
    · have hn : v 1 ≠ 0 := by
        intro hz1
        apply hne
        ext i
        fin_cases i <;> simp [hz, hz1]
      have he : η = 1 := by
        apply (mul_right_cancel₀ hn)
        linarith
      linarith
    · exact (mul_right_cancel₀ hz h0.symm).le

private theorem positive_projection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → Fin 2 → ℝ) (hu : MemLp u 2 μ)
    (hC : inputCovariance μ u = !![2, 0; 0, 1]) (w : ℝ → Fin 2 → ℝ)
    (hw : IsCovarianceOjaSolution μ u 3 w) (hinit : w 0 = ![2, 1]) :
    Tendsto w atTop (𝓝 ![1, 0]) := by
  have h := (covariance_plasticity μ u hu).2.2.2.2 3 (by norm_num)
  have hc : IsTopEigenvector (inputCovariance μ u) 2 ![1, 0] := by
    rw [hC]
    exact diagonal_top
  exact ((h.2 2 ![1, 0] hc).1 w hw).1 (by
    rw [hinit]
    norm_num [dotProduct, Fin.sum_univ_two])

private theorem negative_projection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → Fin 2 → ℝ) (hu : MemLp u 2 μ)
    (hC : inputCovariance μ u = !![2, 0; 0, 1]) (w : ℝ → Fin 2 → ℝ)
    (hw : IsCovarianceOjaSolution μ u 3 w) (hinit : w 0 = ![-2, 1]) :
    Tendsto w atTop (𝓝 ![-1, 0]) := by
  have h := (covariance_plasticity μ u hu).2.2.2.2 3 (by norm_num)
  have hc : IsTopEigenvector (inputCovariance μ u) 2 ![1, 0] := by
    rw [hC]
    exact diagonal_top
  simpa using ((h.2 2 ![1, 0] hc).1 w hw).2 (by
    rw [hinit]
    norm_num [dotProduct, Fin.sum_univ_two])

private theorem perturbation_decay {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → Fin 2 → ℝ) (hu : MemLp u 2 μ)
    (hC : inputCovariance μ u = !![2, 0; 0, 1]) :
    ∃ δ > 0, ∃ K > 0, ∃ κ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      ∀ w : ℝ → Fin 2 → ℝ, IsCovarianceOjaSolution μ u 3 w →
        (w 0 = ![1, ε] → ∀ t, 0 ≤ t →
          ‖w t - ![1, 0]‖ ≤ K * Real.exp (-κ * t / 3) * |ε|) ∧
        (w 0 = ![-1, ε] → ∀ t, 0 ≤ t →
          ‖w t - ![-1, 0]‖ ≤ K * Real.exp (-κ * t / 3) * |ε|) := by
  have h := (covariance_plasticity μ u hu).2.2.2.2 3 (by norm_num)
  have hc : IsTopEigenvector (inputCovariance μ u) 2 ![1, 0] := by
    rw [hC]
    exact diagonal_top
  obtain ⟨δ, hδ, K, hK, κ, hκ, hd⟩ := (h.2 2 ![1, 0] hc).2
  refine ⟨δ, hδ, K, hK, κ, hκ, fun ε _ hε w hw => ?_⟩
  have hp : ‖![1, ε] - ![1, 0]‖ = |ε| := by
    have he : ![1, ε] - ![1, 0] = ![0, ε] := by
      ext i; fin_cases i <;> simp
    rw [he]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg ε)).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (![0, ε] : Fin 2 → ℝ) 1
  have hn : ‖![-1, ε] + ![1, 0]‖ = |ε| := by
    have he : ![-1, ε] + ![1, 0] = ![0, ε] := by
      ext i; fin_cases i <;> simp
    rw [he]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg ε)).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (![0, ε] : Fin 2 → ℝ) 1
  constructor
  · intro hinit t ht
    simpa only [hinit, hp] using (hd w hw).1 (by simpa only [hinit, hp] using hε) t ht
  · intro hinit t ht
    have he : w t + ![1, 0] = w t - ![-1, 0] := by
      ext i; fin_cases i <;> simp
    simpa only [hinit, hn, he] using (hd w hw).2 (by simpa only [hinit, hn] using hε) t ht

end DomainsTest.Biology.Neuroscience.CovariancePlasticity
