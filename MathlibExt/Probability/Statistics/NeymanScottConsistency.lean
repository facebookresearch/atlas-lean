/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.StrongLaw

/-!
# Consistency of the Neyman–Scott difference-based variance estimate

For independent Gaussian observations with an arbitrary common mean within each pair and a
common positive variance across all pairs, the difference-based estimate converges almost surely
to that variance. Each pair difference cancels its mean and has twice the original variance.
The strong law applies to the half-squared differences, which are identically distributed and
pairwise independent.

## References

* J. Neyman and Elizabeth L. Scott, *Consistent Estimates Based on Partially Consistent
  Observations*, Econometrica 16 (1948), 1–32, Example 1 (Gaussian incidental means).
* Michael Brand, *RKL: a general, invariant Bayes solution for Neyman-Scott*, arXiv:1707.06366
  (2017), §2.3, equation (1). The difference-based estimate is its two-observation case.
* N. Etemadi, *An Elementary Proof of the Strong Law of Large Numbers*, Zeitschrift für
  Wahrscheinlichkeitstheorie und verwandte Gebiete 55 (1981), 119–122, Theorem 1.
-/

@[expose] public section

namespace WantedExt.Probability.Statistics.NeymanScottWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- **Difference-based variance estimate.** The conditional (difference-based) estimate
`σ̃² = (1 / (2n)) ∑_i (y_{i1} - y_{i2})²`. -/
noncomputable def conditionalVariance {n : ℕ} (y : Fin n → Fin 2 → ℝ) : ℝ :=
  (∑ i, (y i 0 - y i 1) ^ 2) / (2 * n)

/-- **Estimate for equal squared differences.** If a nonempty sample has squared within-pair
difference `s` in every pair, its difference-based variance estimate is `s / 2`. -/
theorem conditionalVariance_eq_of_sq_sub_eq {n : ℕ} (hn : 0 < n) (y : Fin n → Fin 2 → ℝ)
    (s : ℝ) (hs : ∀ i, (y i 0 - y i 1) ^ 2 = s) : conditionalVariance y = s / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [conditionalVariance, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Consistency of the conditional estimate.** Let `μ` be a probability
measure and `y i t`, `i ∈ ℕ`, `t ∈ {0, 1}`, independent real random variables with `y i t`
Gaussian of mean `α_i` (arbitrary reals) and variance `σ² > 0`. Then the difference-based estimate
`σ̃²_n = (1 / (2n)) ∑_{i < n} (y_{i1} - y_{i2})² = 2 σ̂²_n` converges to `σ²` almost surely.

Sources: J. Neyman and E. L. Scott, "Consistent estimates based on partially consistent
observations", Econometrica 16 (1948) 1–32; derived. -/
theorem conditionalVariance_consistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (α : ℕ → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq)
    (y : ℕ → Fin 2 → Ω → ℝ) (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (α i) σsq) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => conditionalVariance (fun (i : Fin n) t => y i t ω)) atTop
      (𝓝 (σsq : ℝ)) := by
  -- For a non-a.e.-measurable function, `Measure.map` would be a Dirac mass.
  have hy (i : ℕ) (t : Fin 2) : HasLaw (y i t) (gaussianReal (α i) σsq) μ := by
    refine ⟨?_, hlaw i t⟩
    by_contra hmeas
    have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hmeas (IsProbabilityMeasure.ne_zero μ)
    rw [hlaw i t] at hmap
    have hv := congrArg (fun ν : Measure ℝ => Var[id; ν]) hmap
    rw [variance_id_gaussianReal, variance_dirac] at hv
    exact hσ.ne' (NNReal.coe_eq_zero.mp hv)
  let D (i : ℕ) (ω : Ω) := y i 0 ω - y i 1 ω
  have hD (i : ℕ) : HasLaw (D i) (gaussianReal 0 (σsq + σsq)) μ := by
    have hi : IndepFun (y i 0) (y i 1) μ :=
      hind.indepFun (i := (i, 0)) (j := (i, 1)) (by simp)
    have hneg : IndepFun (y i 0) (-y i 1) μ := hi.comp measurable_id measurable_neg
    refine ⟨(hy i 0).aemeasurable.sub (hy i 1).aemeasurable, ?_⟩
    change μ.map (y i 0 - y i 1) = _
    rw [sub_eq_add_neg, gaussianReal_add_gaussianReal_of_indepFun hneg (hy i 0)
      (gaussianReal_neg (hy i 1)), add_neg_cancel]
  let X (i : ℕ) (ω : Ω) := D i ω ^ 2 / 2
  have hindX : Pairwise (fun i j => IndepFun (X i) (X j) μ) := by
    intro i j hij
    have hne (a b : Fin 2) : (i, a) ≠ (j, b) := fun h => hij (congrArg Prod.fst h)
    have hp := hind.indepFun_prodMk_prodMk₀ (fun p => (hy p.1 p.2).aemeasurable)
      (i, 0) (i, 1) (j, 0) (j, 1) (hne 0 0) (hne 0 1) (hne 1 0) (hne 1 1)
    have hg : Measurable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 / 2) := by fun_prop
    exact hp.comp hg hg
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) μ μ :=
    ((hD i).identDistrib (hD 0)).comp (show Measurable (fun x : ℝ => x ^ 2 / 2) by fun_prop)
  have hmem : MemLp (D 0) 2 μ := (hD 0).memLp (memLp_id_gaussianReal 2)
  have hint : Integrable (X 0) μ := hmem.integrable_sq.div_const 2
  have hmeanD : μ[D 0] = 0 := (hD 0).integral_eq.trans integral_id_gaussianReal
  have hsq : (∫ ω, D 0 ω ^ 2 ∂μ) = (σsq : ℝ) + σsq := by
    simpa only [variance_eq_integral (hD 0).aemeasurable, hmeanD, sub_zero, NNReal.coe_add]
      using (hD 0).variance_eq.trans variance_id_gaussianReal
  have hmean : μ[X 0] = (σsq : ℝ) := by
    change (∫ ω, D 0 ω ^ 2 / 2 ∂μ) = _
    rw [integral_div, hsq]
    ring
  have hlimit := strong_law_ae_real X hint hindX hident
  rw [hmean] at hlimit
  filter_upwards [hlimit] with ω hω
  convert hω using 1
  funext n
  rw [conditionalVariance, Fin.sum_univ_eq_sum_range (fun i : ℕ => (D i ω) ^ 2) n,
    div_mul_eq_div_div, ← Finset.sum_div]

end WantedExt.Probability.Statistics.NeymanScottWanted
