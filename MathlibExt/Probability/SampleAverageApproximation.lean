/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.StrongLaw
import Mathlib.Order.Filter.Finite

/-!
# Consistency of sample average approximation over finitely many decisions

For a nonempty finite decision type, pairwise independent and identically distributed draws
on a probability space, and real losses integrable under the common law,
`ae_finite_sample_average_consistency` proves almost-sure uniform convergence of the sample
average objectives to the expected objective. On the same paths, every empirical minimizer
is a true minimizer for all sufficiently large sample sizes.

## References

* Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński, *Lectures on Stochastic
  Programming: Modeling and Theory*, SIAM and MPS, 2009, §5.3.1, pp. 181–182, especially
  (5.85)–(5.90). The finite-set comparison of objective gaps also gives eventual inclusion
  from the strong law; here we do not use the section's exponential rate assumptions.
  https://bpb-us-e1.wpmucdn.com/sites.gatech.edu/dist/4/1470/files/2021/03/SPbook.pdf
* The book's finite-set analysis is based on Anton J. Kleywegt, Alexander Shapiro, and
  Tito Homem-de-Mello, *The Sample Average Approximation Method for Stochastic Discrete
  Optimization*, SIAM Journal on Optimization 12(2) (2002), pp. 479–502.
  https://doi.org/10.1137/S1052623499363220
-/

public section

open Filter MeasureTheory
open scoped Function Topology

namespace ProbabilityTheory

/-- **Consistency of sample average approximation over finitely many decisions.** Let `X` be
finite and nonempty, and let the draws `ξ i` be pairwise independent, almost everywhere measurable
and identically distributed on the probability space with measure `μ`. For each decision `x`,
assume the real loss `C x` is integrable under the common law `μ.map (ξ 0)`. The true objective
`f x` is the expectation of `C x (ξ 0 ω)`. The empirical objective `fhat n ω x` averages the
losses of draws `0` through `n - 1` for `n > 0`, and is zero for `n = 0` by Lean's division
convention. For almost every `ω`, the sup norm of `fhat n ω - f` (the maximum absolute error)
tends to zero, and for all sufficiently large `n`, every global minimizer of `fhat n ω` is a
global minimizer of `f`, with no uniqueness assumption. This is the almost-sure finite-set
version of the comparisons in Shapiro, Dentcheva, and Ruszczyński, *Lectures on Stochastic
Programming: Modeling and Theory* (2009), §5.3.1, pp. 181–182. -/
theorem ae_finite_sample_average_consistency {X Ω S : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → S) (C : X → S → ℝ)
    (hξ_indep : Pairwise ((· ⟂ᵢ[μ] ·) on ξ))
    (hξ_law : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hC : ∀ x, Integrable (C x) (μ.map (ξ 0))) :
    let f : X → ℝ := fun x => ∫ ω, C x (ξ 0 ω) ∂μ
    let fhat (n : ℕ) (ω : Ω) (x : X) := (∑ i ∈ Finset.range n, C x (ξ i ω)) / (n : ℝ)
    ∀ᵐ ω ∂μ, Tendsto (fun n => ‖fhat n ω - f‖) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, {x | IsMinOn (fhat n ω) Set.univ x} ⊆ {x | IsMinOn f Set.univ x} := by
  intro f fhat
  have hpoint (x : X) : ∀ᵐ ω ∂μ, Tendsto (fun n => fhat n ω x) atTop (𝓝 (f x)) := by
    have hmeas (i : ℕ) : AEMeasurable (C x) (μ.map (ξ i)) :=
      (hξ_law i).map_eq.symm ▸ (hC x).aestronglyMeasurable.aemeasurable
    have hind (i j : ℕ) (hij : i ≠ j) : (C x ∘ ξ i) ⟂ᵢ[μ] (C x ∘ ξ j) :=
      (hξ_indep hij).comp₀ (hξ_law i).aemeasurable_fst (hξ_law j).aemeasurable_fst
        (hmeas i) (hmeas j)
    exact strong_law_ae_real (fun i => C x ∘ ξ i)
      ((hC x).comp_aemeasurable (hξ_law 0).aemeasurable_fst)
      hind (fun i => (hξ_law i).comp_of_aemeasurable (hmeas i))
  filter_upwards [ae_all_iff.mpr hpoint] with ω hω
  have hconv : Tendsto (fun n => fhat n ω) atTop (𝓝 f) := tendsto_pi_nhds.mpr hω
  refine ⟨by simpa using (hconv.sub_const f).norm, ?_⟩
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  -- Each strict comparison with a true minimizer eventually persists in the sample objectives.
  have hstable (x : X) : ∀ᶠ n in atTop, f x₀ < f x → fhat n ω x₀ < fhat n ω x := by
    by_cases h : f x₀ < f x
    · exact ((hω x₀).eventually_lt (hω x) h).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ hlt => (h hlt).elim
  filter_upwards [eventually_all.mpr hstable] with n hn x hx
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff] at hx ⊢
  have hle : f x ≤ f x₀ := le_of_not_gt fun h => (not_lt_of_ge (hx x₀)) (hn x h)
  exact fun y => hle.trans (hx₀ y (Finset.mem_univ y))

end ProbabilityTheory
