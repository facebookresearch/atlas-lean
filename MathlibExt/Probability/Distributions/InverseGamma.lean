/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gamma

/-!
# The inverse-gamma law and its truncation to an interval

For a shape `a` and a rate `r`, the inverse-gamma law is the law of `1 / G` when `G` has the gamma
law `gammaMeasure a r` with density `r ^ a x ^ (a - 1) e ^ (-r x) / Γ(a)` on `x ≥ 0`. Bayesian
mixture models use it as a prior on a component variance, often restricted to an interval
`[L, U]`; the restricted prior is the inverse-gamma law conditioned on `[L, U]`.

## Main definitions

* `invGammaMeasure a r`: the pushforward of `gammaMeasure a r` along `x ↦ x⁻¹`.
* `truncInvGammaMeasure a r L U`: `invGammaMeasure a r` conditioned on `[L, U]`.

## Main results

* `isProbabilityMeasure_invGammaMeasure`: for `a, r > 0` the inverse-gamma law is a probability
  measure.
* `invGammaMeasure_Icc`: the mass of `[L, U]` with `0 < L ≤ U` is the gamma mass of
  `[U⁻¹, L⁻¹]`, and `invGammaMeasure_Icc_pos`: it is positive when `a, r > 0` and
  `0 < L < U`.
* `ae_pos_invGammaMeasure`: the inverse-gamma law lives on `(0, ∞)`.
* `isProbabilityMeasure_truncInvGammaMeasure` and `ae_mem_truncInvGammaMeasure`: for `a, r > 0`
  and `0 < L < U`, the truncated law is a probability measure carried by `[L, U]`.

## References

* X. Hao, R. Jiang and T. Chen, "Clustering 16S rRNA for OTU prediction: a method of
  unsupervised Bayesian clustering", *Bioinformatics* 27(5) (2011), 611–618, Section 2.1
  ("Gaussian mixture model") and Section 2.4 ("Prior setting"),
  <https://doi.org/10.1093/bioinformatics/btq725>, PMCID PMC3042185.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal

/-- **Inverse-gamma law.** For real numbers `a` (shape) and `r` (rate), `invGammaMeasure a r` is
the pushforward of the gamma law `gammaMeasure a r`, whose density is
`r ^ a x ^ (a - 1) e ^ (-r x) / Γ(a)` for `x ≥ 0` and `0` for `x < 0`, along the map `x ↦ x⁻¹`.
It is the law of `1 / G` when `G` has law `gammaMeasure a r`. Lean's convention
`(0 : ℝ)⁻¹ = 0` is used for the map at `0`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def invGammaMeasure (a r : ℝ) : Measure ℝ :=
  (gammaMeasure a r).map fun x => x⁻¹

/-- **The inverse-gamma law is a probability measure.** Let `a` and `r` be positive real numbers.
Then `invGammaMeasure a r` is a probability measure on `ℝ`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem isProbabilityMeasure_invGammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsProbabilityMeasure (invGammaMeasure a r) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr this

/-- **Masses of the inverse-gamma law.** Let `a` and `r` be real numbers and let `s` be a
measurable subset of `ℝ`. Then `invGammaMeasure a r s` is the mass that `gammaMeasure a r` gives
to the preimage `{x | x⁻¹ ∈ s}`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem invGammaMeasure_apply (a r : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    invGammaMeasure a r s = gammaMeasure a r ((fun x => x⁻¹) ⁻¹' s) :=
  Measure.map_apply measurable_inv hs

/-- **Inverse-gamma mass of an interval of positive numbers.** Let `a` and `r` be real numbers and
let `L` and `U` be real numbers with `0 < L ≤ U`. Then the mass of `[L, U]` under
`invGammaMeasure a r` equals the mass of `[U⁻¹, L⁻¹]` under `gammaMeasure a r`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem invGammaMeasure_Icc (a r : ℝ) {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) :
    invGammaMeasure a r (Icc L U) = gammaMeasure a r (Icc U⁻¹ L⁻¹) := by
  rw [invGammaMeasure_apply a r measurableSet_Icc]
  congr 1
  ext x
  have hU : 0 < U := hL.trans_le hLU
  simp only [mem_preimage, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : 0 < x := by
      by_contra hx
      have : x⁻¹ ≤ 0 := inv_nonpos.mpr (not_lt.mp hx)
      linarith
    exact ⟨(inv_le_comm₀ hU hx).mpr h2, (le_inv_comm₀ hL hx).mp h1⟩
  · rintro ⟨h1, h2⟩
    have hx : 0 < x := (inv_pos.mpr hU).trans_le h1
    exact ⟨(le_inv_comm₀ hL hx).mpr h2, (inv_le_comm₀ hU hx).mp h1⟩

/-- **Inverse-gamma mass of a nondegenerate positive interval is positive.** Let `a`, `r`, `L` and
`U` be real numbers with `0 < a`, `0 < r` and `0 < L < U`. Then `invGammaMeasure a r` gives
positive mass to `[L, U]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem invGammaMeasure_Icc_pos {a r L U : ℝ} (ha : 0 < a) (hr : 0 < r) (hL : 0 < L)
    (hLU : L < U) : 0 < invGammaMeasure a r (Icc L U) := by
  have hU : 0 < U := hL.trans hLU
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [invGammaMeasure_Icc a r hL hLU.le, gammaMeasure, withDensity_apply _ measurableSet_Icc,
    setLIntegral_pos_iff hm]
  have hsub : Icc U⁻¹ L⁻¹ ⊆ Function.support (gammaPDF a r) ∩ Icc U⁻¹ L⁻¹ := by
    intro x hx
    refine ⟨?_, hx⟩
    have hx0 : 0 < x := (inv_pos.mpr hU).trans_le hx.1
    rw [Function.mem_support, gammaPDF]
    exact (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha hr hx0)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Icc, ENNReal.ofReal_pos, sub_pos]
  exact (inv_lt_inv₀ hU hL).mpr hLU

/-- **The inverse-gamma law lives on the positive half-line.** Let `a` and `r` be real numbers.
Then `invGammaMeasure a r`-almost every real number is positive.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem ae_pos_invGammaMeasure (a r : ℝ) : ∀ᵐ x ∂invGammaMeasure a r, 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by
    ext x
    simp
  rw [hset, invGammaMeasure_apply a r measurableSet_Iic]
  have hpre : (fun x : ℝ => x⁻¹) ⁻¹' Iic 0 = Iic 0 := by
    ext x
    simp
  rw [hpre, gammaMeasure, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr Iio_ae_eq_Iic.symm]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- **Inverse-gamma law truncated to an interval.** For real numbers `a` (shape), `r` (rate), `L`
and `U`, `truncInvGammaMeasure a r L U` is the inverse-gamma law `invGammaMeasure a r`
conditioned on the interval `[L, U]`: the measure `μ [L, U]⁻¹ • μ.restrict [L, U]` with
`μ = invGammaMeasure a r`, computed in `[0, ∞]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model") and Section 2.4 ("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def truncInvGammaMeasure (a r L U : ℝ) : Measure ℝ :=
  (invGammaMeasure a r)[|Icc L U]

/-- **Masses of the truncated inverse-gamma law.** Let `a`, `r`, `L` and `U` be real numbers and
let `t` be any subset of `ℝ`. Then the mass of `t` under `truncInvGammaMeasure a r L U` is
`μ ([L, U] ∩ t) / μ [L, U]` with `μ = invGammaMeasure a r`, computed in `[0, ∞]` as
`(μ [L, U])⁻¹ * μ ([L, U] ∩ t)`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem truncInvGammaMeasure_apply (a r L U : ℝ) (t : Set ℝ) :
    truncInvGammaMeasure a r L U t =
      (invGammaMeasure a r (Icc L U))⁻¹ * invGammaMeasure a r (Icc L U ∩ t) :=
  cond_apply measurableSet_Icc _ t

/-- **The truncated inverse-gamma law is a probability measure.** Let `a`, `r`, `L` and `U` be
real numbers with `0 < a`, `0 < r` and `0 < L < U`. Then `truncInvGammaMeasure a r L U` is a
probability measure on `ℝ`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem isProbabilityMeasure_truncInvGammaMeasure {a r L U : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hL : 0 < L) (hLU : L < U) : IsProbabilityMeasure (truncInvGammaMeasure a r L U) := by
  have := isProbabilityMeasure_invGammaMeasure ha hr
  exact cond_isProbabilityMeasure (invGammaMeasure_Icc_pos ha hr hL hLU).ne'

/-- **The truncated inverse-gamma law is carried by its interval.** Let `a`, `r`, `L` and `U` be
real numbers. Then `truncInvGammaMeasure a r L U`-almost every real number lies in `[L, U]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem ae_mem_truncInvGammaMeasure (a r L U : ℝ) :
    ∀ᵐ v ∂truncInvGammaMeasure a r L U, v ∈ Icc L U :=
  ae_cond_mem measurableSet_Icc

end ProbabilityTheory
