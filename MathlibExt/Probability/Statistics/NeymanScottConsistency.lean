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

namespace MathlibExt.Probability.Statistics.NeymanScott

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

private theorem hasLaw_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {a : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hlaw : μ.map X = gaussianReal a v) : HasLaw X (gaussianReal a v) μ := by
  refine ⟨?_, hlaw⟩
  -- For a non-a.e.-measurable function, `Measure.map` would be a Dirac mass.
  by_contra hmeas
  have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hmeas (IsProbabilityMeasure.ne_zero μ)
  rw [hlaw] at hmap
  have hvar := congrArg (fun ν : Measure ℝ => Var[id; ν]) hmap
  rw [variance_id_gaussianReal, variance_dirac] at hvar
  exact hv.ne' (NNReal.coe_eq_zero.mp hvar)

private theorem hasLaw_sub_of_same_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {a : ℝ} {v : ℝ≥0} (hind : IndepFun X Y μ)
    (hX : HasLaw X (gaussianReal a v) μ) (hY : HasLaw Y (gaussianReal a v) μ) :
    HasLaw (X - Y) (gaussianReal 0 (v + v)) μ := by
  have hneg : IndepFun X (-Y) μ := hind.comp measurable_id measurable_neg
  refine ⟨hX.aemeasurable.sub hY.aemeasurable, ?_⟩
  rw [sub_eq_add_neg, gaussianReal_add_gaussianReal_of_indepFun hneg hX (gaussianReal_neg hY),
    add_neg_cancel]

private theorem integrable_sq_and_integral_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D : Ω → ℝ} {v : ℝ≥0} (hD : HasLaw D (gaussianReal 0 v) μ) :
    Integrable (fun ω => D ω ^ 2) μ ∧ (∫ ω, D ω ^ 2 ∂μ) = (v : ℝ) := by
  have hmem : MemLp D 2 μ := hD.memLp (memLp_id_gaussianReal 2)
  have hmean : μ[D] = 0 := hD.integral_eq.trans integral_id_gaussianReal
  refine ⟨hmem.integrable_sq, ?_⟩
  simpa only [variance_eq_integral hD.aemeasurable, hmean, sub_zero]
    using hD.variance_eq.trans variance_id_gaussianReal

/-- The difference-based variance estimate is unbiased for a nonempty sample of Gaussian pairs
with common positive variance and an arbitrary mean per pair. Only independence within each pair
is needed. -/
theorem integral_conditionalVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq)
    (y : Fin n → Fin 2 → Ω → ℝ) (hind : ∀ i, IndepFun (y i 0) (y i 1) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (α i) σsq) :
    ∫ ω, conditionalVariance (fun i t => y i t ω) ∂μ = (σsq : ℝ) := by
  have hsq (i : Fin n) : Integrable (fun ω => (y i 0 ω - y i 1 ω) ^ 2) μ ∧
      (∫ ω, (y i 0 ω - y i 1 ω) ^ 2 ∂μ) = (σsq : ℝ) + σsq := by
    simpa only [NNReal.coe_add, Pi.sub_apply] using integrable_sq_and_integral_eq_of_hasLaw
      (hasLaw_sub_of_same_gaussianReal (hind i) (hasLaw_of_map_eq_gaussianReal hσ (hlaw i 0))
        (hasLaw_of_map_eq_gaussianReal hσ (hlaw i 1)))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [conditionalVariance]
  rw [integral_div, integral_finsetSum _ (fun i _ => (hsq i).1)]
  simp only [fun i => (hsq i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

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
  have hy (i : ℕ) (t : Fin 2) : HasLaw (y i t) (gaussianReal (α i) σsq) μ :=
    hasLaw_of_map_eq_gaussianReal hσ (hlaw i t)
  let D (i : ℕ) (ω : Ω) := y i 0 ω - y i 1 ω
  have hD (i : ℕ) : HasLaw (D i) (gaussianReal 0 (σsq + σsq)) μ :=
    hasLaw_sub_of_same_gaussianReal (hind.indepFun (i := (i, 0)) (j := (i, 1)) (by simp))
      (hy i 0) (hy i 1)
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
  have hsq := integrable_sq_and_integral_eq_of_hasLaw (hD 0)
  have hint : Integrable (X 0) μ := hsq.1.div_const 2
  have hmean : μ[X 0] = (σsq : ℝ) := by
    change (∫ ω, D 0 ω ^ 2 / 2 ∂μ) = _
    rw [integral_div, hsq.2, NNReal.coe_add]
    ring
  have hlimit := strong_law_ae_real X hint hindX hident
  rw [hmean] at hlimit
  filter_upwards [hlimit] with ω hω
  convert hω using 1
  funext n
  rw [conditionalVariance, Fin.sum_univ_eq_sum_range (fun i : ℕ => (D i ω) ^ 2) n,
    div_mul_eq_div_div, ← Finset.sum_div]

end MathlibExt.Probability.Statistics.NeymanScott
