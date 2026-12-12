/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Updating a spike-and-slab measure

Bayes reweighting must update the atom as well as the continuous component. The measure identity
below does not pretend that the prior has a Lebesgue density. For additive normal noise we also
compute the Gaussian inclusion weight in the odds form, which avoids dividing two small densities.
-/

@[expose] public section

namespace ProbabilityTheory.SpikeSlab

open MeasureTheory Real
open scoped ENNReal NNReal

/-- The measure `p ν + (1 - p) δₛ` on a measurable space, with slab `ν` and spike at `s`.
The weights are converted by `ENNReal.ofReal`; this is a probability mixture for `0 ≤ p ≤ 1`
when `ν` is a probability measure.
Sources: Privé, Arbel and Vilhjálmsson (2020), §3.5, eq. (4), doi:10.1093/bioinformatics/btaa1029;
the arbitrary slab and spike location are a generalization. -/
noncomputable def mixture {α : Type*} [MeasurableSpace α] (p : ℝ) (s : α)
    (ν : Measure α) : Measure α :=
  ENNReal.ofReal p • ν + ENNReal.ofReal (1 - p) • Measure.dirac s

/-- On a measurable space, if `ν` is a probability measure and `0 ≤ p ≤ 1`, then
`p ν + (1 - p) δₛ` is a probability measure for every spike location `s`.
Sources: derived here from the mixture weights in Privé et al. (2020), §3.5, eq. (4),
doi:10.1093/bioinformatics/btaa1029. -/
theorem isProbabilityMeasure_mixture {α : Type*} [MeasurableSpace α] {p : ℝ} (s : α)
    (ν : Measure α) [IsProbabilityMeasure ν] (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsProbabilityMeasure (mixture p s ν) := by
  constructor
  simp only [mixture, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp')]
  simp

/-- On a measurable space with measurable singletons, let `0 ≤ p ≤ 1`, let `a,b ≥ 0` be the
slab and spike evidences, and suppose `d = p a + (1-p)b > 0`. If weighting the prior slab `ν`
by the likelihood `L` gives `a ν'`, and `L(s) = b`, then weighting the entire mixture gives
`d` times the mixture with slab `ν'` and inclusion weight `p a / d`. The algebraic identity
only requires real `a,b` with positive `d`, using positive parts as measure scalars.
Sources: Bayes' rule, derived here in measure form; Privé et al. (2020), §3.5, eqs. (6)–(7),
doi:10.1093/bioinformatics/btaa1029, give the Gaussian case. -/
theorem withDensity_mixture {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p a b : ℝ} {s : α} {ν ν' : Measure α} {L : α → ℝ≥0∞}
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : 0 < p * a + (1 - p) * b) (hslab : ν.withDensity L = ENNReal.ofReal a • ν')
    (hspike : L s = ENNReal.ofReal b) :
    (mixture p s ν).withDensity L = ENNReal.ofReal (p * a + (1 - p) * b) •
      mixture (p * a / (p * a + (1 - p) * b)) s ν' := by
  let d := p * a + (1 - p) * b
  have hd' : d ≠ 0 := hd.ne'
  have hs : d * (p * a / d) = p * a := by field_simp
  have hz : d * (1 - p * a / d) = (1 - p) * b := by
    rw [mul_sub, hs, mul_one]
    dsimp [d]
    ring
  unfold mixture
  rw [withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure,
    dirac_withDensity, hslab, hspike, smul_add]
  simp only [smul_smul, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp'),
    ← ENNReal.ofReal_mul hd.le, hs, hz]

/-- With slab prior mass `p`, centered Gaussian slab variance `a`, additive Gaussian noise
variance `v` and observation `z`, the inclusion weight is `p φ(z; a+v) / d`, where
`d = p φ(z; a+v) + (1-p) φ(z; v)` and `φ` is a centered Gaussian density. The statistical
interpretation requires `0 ≤ p ≤ 1` and positive variances; division is totalized at zero.
Sources: Privé, Arbel and Vilhjálmsson (2020), §3.5, immediately before eq. (6),
doi:10.1093/bioinformatics/btaa1029. -/
noncomputable def inclusion (p : ℝ) (a v : ℝ≥0) (z : ℝ) : ℝ :=
  p * gaussianPDFReal 0 (a + v) z /
    (p * gaussianPDFReal 0 (a + v) z + (1 - p) * gaussianPDFReal 0 v z)

/-- For `0 ≤ p ≤ 1`, any nonnegative slab and noise variances and any real observation `z`,
the density-ratio inclusion weight lies in `[0,1]`, even with totalized division.
Sources: derived here from Privé et al. (2020), §3.5, eq. (6), doi:10.1093/bioinformatics/btaa1029. -/
theorem inclusion_mem_Icc {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a v : ℝ≥0) (z : ℝ) :
    inclusion p a v z ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := mul_nonneg hp (gaussianPDFReal_nonneg 0 (a + v) z)
  have h₀ := mul_nonneg (sub_nonneg.mpr hp') (gaussianPDFReal_nonneg 0 v z)
  exact ⟨div_nonneg h₁ (add_nonneg h₁ h₀),
    div_le_one_of_le₀ (le_add_of_nonneg_right h₀) (add_nonneg h₁ h₀)⟩

/-- If `0 < p ≤ 1`, the noise variance `v` is positive, the slab variance `a` is nonnegative,
and `z` is real, the inclusion weight equals the reciprocal of one plus the posterior spike odds:
`((1-p)/p) √((a+v)/v) exp(-z² a/(2 v (a+v)))`.
Sources: Privé, Arbel and Vilhjálmsson (2020), §3.5, eq. (6), doi:10.1093/bioinformatics/btaa1029,
with `a = h²/(M p)` and `v = 1/n`; the algebra for arbitrary variances is derived here. -/
theorem inclusion_eq_inv_one_add_odds {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (a v : ℝ≥0)
    (hv : v ≠ 0) (z : ℝ) :
    inclusion p a v z = (1 + (1 - p) / p * √(((a : ℝ) + v) / v) *
      exp (-(z ^ 2) * a / (2 * v * ((a : ℝ) + v))))⁻¹ := by
  have hv' : 0 < (v : ℝ) := by positivity
  have hav : 0 < (a : ℝ) + v := by positivity
  have hφ := gaussianPDFReal_pos 0 (a + v) z (by positivity)
  have hψ := gaussianPDFReal_pos 0 v z hv
  have hratio : gaussianPDFReal 0 v z / gaussianPDFReal 0 (a + v) z =
      √(((a : ℝ) + v) / v) * exp (-(z ^ 2) * a / (2 * v * ((a : ℝ) + v))) := by
    have he : -(z ^ 2) / (2 * v) - -(z ^ 2) / (2 * ((a : ℝ) + v)) =
        -(z ^ 2) * a / (2 * v * ((a : ℝ) + v)) := by field_simp; ring
    rw [← he, Real.exp_sub, Real.sqrt_div hav.le]
    simp only [gaussianPDFReal, NNReal.coe_add, sub_zero,
      Real.sqrt_mul (show 0 ≤ 2 * π by positivity)]
    have hπ : √(2 * π) ≠ 0 := by positivity
    have hs₁ : √(a + (v : ℝ)) ≠ 0 := by positivity
    have hs₀ : √(v : ℝ) ≠ 0 := by positivity
    field_simp
  rw [mul_assoc, ← hratio]
  unfold inclusion
  have hd : 0 < p * gaussianPDFReal 0 (a + v) z + (1 - p) * gaussianPDFReal 0 v z :=
    add_pos_of_pos_of_nonneg (mul_pos hp hφ) (mul_nonneg (sub_nonneg.mpr hp') hψ.le)
  rw [eq_comm, inv_eq_iff_eq_inv, inv_div]
  field_simp
  <;> ring

end ProbabilityTheory.SpikeSlab
