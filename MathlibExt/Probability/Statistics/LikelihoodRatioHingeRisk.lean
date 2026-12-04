/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The hinge risk of a nonnegative score and the likelihood-ratio rule

Let `ρ` be a measure on `Ω`, let `f₀, f₁ : Ω → ℝ` be measurable and `ρ`-integrable (densities
with respect to `ρ`), and let `ω` and `δ` be reals. For a score `K : Ω → ℝ` the hinge risk
`hingeRisk ρ f₀ f₁ ω δ K` is

`∫ x, δ * K x * f₀ x ∂ρ + ω * ∫ x, max 0 (δ - δ * K x) * f₁ x ∂ρ`,

the population form of a loss that charges `δ K` on draws from `f₀` and the hinge
`max 0 (δ - δ K)` on draws from `f₁`. The likelihood-ratio rule `likelihoodRatioRule f₀ f₁ ω` is
`1` where `f₀ < ω f₁` and `0` elsewhere.

For reals `δ ≥ 0`, `a ≥ 0` and `k ≥ 0`, `δ k a + ω max 0 (δ - δ k) b ≥ δ min a (ω b)`, with
equality when `k` is the value of the rule. Integrating this bound shows: if `δ ≥ 0` and
`f₀ ≥ 0` almost everywhere, then the rule minimizes the hinge risk over the scores `K` that are
almost everywhere measurable and almost everywhere nonnegative with `K f₀` integrable, and the
minimum is `δ ∫ min f₀ (ω f₁) dρ`. If moreover `δ > 0`, the minimizer is unique off ties: such a
score whose risk is at most that of the rule has `min K 1` equal to the rule `ρ`-almost
everywhere on `{f₀ ≠ ω f₁}`.

## Main results

* `min_le_hingeIntegrand`, `hingeIntegrand_likelihoodRatioRule`: the pointwise bound and its
  equality case at the rule.
* `min_one_eq_likelihoodRatioRule_of_hingeIntegrand_le`: a score value that attains the
  pointwise minimum off a tie agrees with the rule after truncation at `1`.
* `hingeRisk_likelihoodRatioRule`: the risk of the rule is `δ ∫ min f₀ (ω f₁) dρ`.
* `hingeRisk_likelihoodRatioRule_le`: the rule minimizes the hinge risk over nonnegative scores.
* `ae_min_one_eq_likelihoodRatioRule`: a nonnegative score with no larger risk agrees with the
  rule after truncation at `1`, `ρ`-almost everywhere off ties.

## References

* M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill,
  Z. Chi and D. Aguiar, *Deep statistical modelling of nanopore sequencing translocation times
  reveals latent non-B DNA structures*, Bioinformatics 39 (Suppl. 1) (2023), i242–i251,
  <https://doi.org/10.1093/bioinformatics/btad220>, Section 4.2, Proposition 1.
-/

namespace MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk

@[expose] public section

open MeasureTheory

variable {Ω : Type*}

/-- **Likelihood-ratio rule.** For functions `f₀ f₁ : Ω → ℝ`, a real `ω` and `x : Ω`,
`likelihoodRatioRule f₀ f₁ ω x` is `1` if `f₀ x < ω * f₁ x` and `0` otherwise; in particular a
tie `f₀ x = ω * f₁ x` gives `0`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
noncomputable def likelihoodRatioRule (f₀ f₁ : Ω → ℝ) (ω : ℝ) (x : Ω) : ℝ :=
  if f₀ x < ω * f₁ x then 1 else 0

private theorem likelihoodRatioRule_nonneg (f₀ f₁ : Ω → ℝ) (ω : ℝ) (x : Ω) :
    0 ≤ likelihoodRatioRule f₀ f₁ ω x := by
  unfold likelihoodRatioRule
  split_ifs <;> norm_num

/-- **Pointwise lower bound of the hinge integrand.** For reals `δ`, `ω`, `a`, `b` and `k` with
`δ ≥ 0`, `a ≥ 0` and `k ≥ 0`,
`δ * min a (ω * b) ≤ δ * k * a + ω * (max 0 (δ - δ * k) * b)`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1
(pointwise form). -/
theorem min_le_hingeIntegrand {δ ω a b k : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hk : 0 ≤ k) :
    δ * min a (ω * b) ≤ δ * k * a + ω * (max 0 (δ - δ * k) * b) := by
  have h₁ : min a (ω * b) ≤ a := min_le_left _ _
  have h₂ : min a (ω * b) ≤ ω * b := min_le_right _ _
  rcases le_total k 1 with hk1 | hk1
  · rw [max_eq_right (by nlinarith [mul_nonneg hδ (sub_nonneg.2 hk1)])]
    have e₁ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hδ hk)
    have e₂ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hδ (sub_nonneg.2 hk1))
    nlinarith
  · rw [max_eq_left (by nlinarith [mul_nonneg hδ (sub_nonneg.2 hk1)])]
    have e₁ := mul_le_mul_of_nonneg_left h₁ hδ
    have e₂ := mul_nonneg (mul_nonneg hδ ha) (sub_nonneg.2 hk1)
    nlinarith

/-- **The likelihood-ratio rule attains the pointwise minimum.** For functions
`f₀ f₁ : Ω → ℝ`, reals `ω` and `δ` with `δ ≥ 0`, and `x : Ω`, the hinge integrand at the value
`k = likelihoodRatioRule f₀ f₁ ω x` equals `δ * min (f₀ x) (ω * f₁ x)`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
theorem hingeIntegrand_likelihoodRatioRule (f₀ f₁ : Ω → ℝ) {ω δ : ℝ} (hδ : 0 ≤ δ) (x : Ω) :
    δ * likelihoodRatioRule f₀ f₁ ω x * f₀ x
        + ω * (max 0 (δ - δ * likelihoodRatioRule f₀ f₁ ω x) * f₁ x) =
      δ * min (f₀ x) (ω * f₁ x) := by
  unfold likelihoodRatioRule
  split_ifs with h
  · rw [min_eq_left h.le, mul_one, sub_self, max_self, zero_mul, mul_zero, add_zero]
  · rw [min_eq_right (not_lt.1 h), mul_zero, sub_zero, max_eq_right hδ]
    ring

/-- **Pointwise uniqueness of the hinge minimizer off ties.** Let `f₀ f₁ : Ω → ℝ`, reals `ω`,
`δ` and `k`, and `x : Ω` satisfy `δ > 0`, `f₀ x ≥ 0`, `k ≥ 0` and `f₀ x ≠ ω * f₁ x`. If
`δ * k * f₀ x + ω * (max 0 (δ - δ * k) * f₁ x) ≤ δ * min (f₀ x) (ω * f₁ x)`, then
`min k 1 = likelihoodRatioRule f₀ f₁ ω x`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1
(pointwise form). -/
theorem min_one_eq_likelihoodRatioRule_of_hingeIntegrand_le (f₀ f₁ : Ω → ℝ) {ω δ k : ℝ}
    {x : Ω} (hδ : 0 < δ) (ha : 0 ≤ f₀ x) (hk : 0 ≤ k) (hne : f₀ x ≠ ω * f₁ x)
    (hle : δ * k * f₀ x + ω * (max 0 (δ - δ * k) * f₁ x) ≤ δ * min (f₀ x) (ω * f₁ x)) :
    min k 1 = likelihoodRatioRule f₀ f₁ ω x := by
  unfold likelihoodRatioRule
  split_ifs with h
  · rw [min_eq_left h.le] at hle
    rw [min_eq_right]
    by_contra hk1
    have hk1' : k < 1 := not_le.1 hk1
    rw [max_eq_right (by nlinarith [mul_pos hδ (sub_pos.2 hk1')])] at hle
    nlinarith [mul_pos (mul_pos hδ (sub_pos.2 hk1')) (sub_pos.2 h)]
  · have h' : ω * f₁ x < f₀ x := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
    rw [min_eq_right h'.le] at hle
    rcases eq_or_lt_of_le hk with h0 | h0
    · rw [← h0]
      exact min_eq_left zero_le_one
    · exfalso
      rcases le_total k 1 with hk1 | hk1
      · rw [max_eq_right (by nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hk1)])] at hle
        nlinarith [mul_pos (mul_pos hδ h0) (sub_pos.2 h')]
      · rw [max_eq_left (by nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hk1)])] at hle
        nlinarith [mul_nonneg (mul_nonneg hδ.le ha) (sub_nonneg.2 hk1),
          mul_pos hδ (sub_pos.2 h')]

variable [MeasurableSpace Ω]

/-- **Hinge risk of a score.** For a measure `ρ` on `Ω`, functions `f₀ f₁ K : Ω → ℝ` and reals
`ω` and `δ`, `hingeRisk ρ f₀ f₁ ω δ K` is

`∫ x, δ * K x * f₀ x ∂ρ + ω * ∫ x, max 0 (δ - δ * K x) * f₁ x ∂ρ`.

Both integrals are Bochner integrals, so a non-integrable integrand contributes `0`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (the
functional `J`). -/
noncomputable def hingeRisk (ρ : Measure Ω) (f₀ f₁ : Ω → ℝ) (ω δ : ℝ) (K : Ω → ℝ) : ℝ :=
  (∫ x, δ * K x * f₀ x ∂ρ) + ω * ∫ x, max 0 (δ - δ * K x) * f₁ x ∂ρ

private theorem measurable_likelihoodRatioRule {f₀ f₁ : Ω → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (ω : ℝ) : Measurable (likelihoodRatioRule f₀ f₁ ω) := by
  unfold likelihoodRatioRule
  exact Measurable.ite (measurableSet_lt hf₀ (hf₁.const_mul ω)) measurable_const
    measurable_const

private theorem integrable_hinge_mul {ρ : Measure Ω} {f₁ K : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hK : AEMeasurable K ρ) (hK0 : ∀ᵐ x ∂ρ, 0 ≤ K x) (hi₁ : Integrable f₁ ρ) :
    Integrable (fun x => max 0 (δ - δ * K x) * f₁ x) ρ := by
  refine (hi₁.norm.const_mul δ).mono' ?_ ?_
  · exact ((aemeasurable_const.max ((hK.const_mul δ).const_sub δ)).mul
      hi₁.aemeasurable).aestronglyMeasurable
  · filter_upwards [hK0] with x hx
    rw [norm_mul, Real.norm_of_nonneg (le_max_left _ _)]
    exact mul_le_mul_of_nonneg_right (max_le hδ (by nlinarith [mul_nonneg hδ hx]))
      (norm_nonneg _)

private theorem integrable_likelihoodRatioRule_mul {ρ : Measure Ω} {f₀ f₁ g : Ω → ℝ} {ω : ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hg : Integrable g ρ) :
    Integrable (fun x => likelihoodRatioRule f₀ f₁ ω x * g x) ρ := by
  refine hg.norm.mono' (((measurable_likelihoodRatioRule hf₀ hf₁ ω).aemeasurable.mul
    hg.aemeasurable).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (one_mul _).le
  unfold likelihoodRatioRule
  split_ifs <;> simp

private theorem integrable_min {ρ : Measure Ω} {f₀ f₁ : Ω → ℝ} {ω : ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hi₀ : Integrable f₀ ρ) (hi₁ : Integrable f₁ ρ) :
    Integrable (fun x => min (f₀ x) (ω * f₁ x)) ρ := by
  refine (hi₀.norm.fun_add (hi₁.const_mul ω).norm).mono'
    (hf₀.min (hf₁.const_mul ω)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rcases min_choice (f₀ x) (ω * f₁ x) with h | h <;> rw [h] <;>
    linarith [norm_nonneg (f₀ x), norm_nonneg (ω * f₁ x)]

private theorem integrable_hingeIntegrand {ρ : Measure Ω} {f₀ f₁ K : Ω → ℝ} {ω δ : ℝ}
    (hδ : 0 ≤ δ) (hK : AEMeasurable K ρ) (hK0 : ∀ᵐ x ∂ρ, 0 ≤ K x)
    (hKi : Integrable (fun x => K x * f₀ x) ρ) (hi₁ : Integrable f₁ ρ) :
    Integrable (fun x => δ * K x * f₀ x + ω * (max 0 (δ - δ * K x) * f₁ x)) ρ := by
  have h₁ : Integrable (fun x => δ * K x * f₀ x) ρ := by
    simpa only [mul_assoc] using hKi.const_mul δ
  exact h₁.fun_add ((integrable_hinge_mul hδ hK hK0 hi₁).const_mul ω)

private theorem hingeRisk_eq_integral {ρ : Measure Ω} {f₀ f₁ K : Ω → ℝ} {ω δ : ℝ}
    (hδ : 0 ≤ δ) (hK : AEMeasurable K ρ) (hK0 : ∀ᵐ x ∂ρ, 0 ≤ K x)
    (hKi : Integrable (fun x => K x * f₀ x) ρ) (hi₁ : Integrable f₁ ρ) :
    hingeRisk ρ f₀ f₁ ω δ K =
      ∫ x, δ * K x * f₀ x + ω * (max 0 (δ - δ * K x) * f₁ x) ∂ρ := by
  have h₁ : Integrable (fun x => δ * K x * f₀ x) ρ := by
    simpa only [mul_assoc] using hKi.const_mul δ
  rw [integral_add h₁ ((integrable_hinge_mul hδ hK hK0 hi₁).const_mul ω),
    integral_const_mul ω (fun x => max 0 (δ - δ * K x) * f₁ x)]
  rfl

/-- **Hinge risk of the likelihood-ratio rule.** Let `ρ` be a measure on `Ω`, let
`f₀ f₁ : Ω → ℝ` be measurable and `ρ`-integrable, and let `ω` and `δ` be reals with `δ ≥ 0`.
Then the hinge risk of `likelihoodRatioRule f₀ f₁ ω` is `δ * ∫ x, min (f₀ x) (ω * f₁ x) ∂ρ`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1. -/
theorem hingeRisk_likelihoodRatioRule {ρ : Measure Ω} {f₀ f₁ : Ω → ℝ} {ω δ : ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hi₀ : Integrable f₀ ρ)
    (hi₁ : Integrable f₁ ρ) (hδ : 0 ≤ δ) :
    hingeRisk ρ f₀ f₁ ω δ (likelihoodRatioRule f₀ f₁ ω) =
      δ * ∫ x, min (f₀ x) (ω * f₁ x) ∂ρ := by
  rw [hingeRisk_eq_integral hδ (measurable_likelihoodRatioRule hf₀ hf₁ ω).aemeasurable
    (ae_of_all _ (likelihoodRatioRule_nonneg f₀ f₁ ω))
    (integrable_likelihoodRatioRule_mul hf₀ hf₁ hi₀) hi₁, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => hingeIntegrand_likelihoodRatioRule f₀ f₁ hδ x)

/-- **The likelihood-ratio rule minimizes the hinge risk.** Let `ρ` be a measure on `Ω`, let
`f₀ f₁ : Ω → ℝ` be measurable and `ρ`-integrable with `f₀ ≥ 0` `ρ`-almost everywhere, and let
`ω` and `δ` be reals with `δ ≥ 0`. For every `ρ`-almost everywhere measurable `K : Ω → ℝ` with
`K ≥ 0` `ρ`-almost everywhere and `x ↦ K x * f₀ x` integrable,
`hingeRisk ρ f₀ f₁ ω δ (likelihoodRatioRule f₀ f₁ ω) ≤ hingeRisk ρ f₀ f₁ ω δ K`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
theorem hingeRisk_likelihoodRatioRule_le {ρ : Measure Ω} {f₀ f₁ K : Ω → ℝ} {ω δ : ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (h₀ : ∀ᵐ x ∂ρ, 0 ≤ f₀ x)
    (hi₀ : Integrable f₀ ρ) (hi₁ : Integrable f₁ ρ) (hδ : 0 ≤ δ) (hK : AEMeasurable K ρ)
    (hK0 : ∀ᵐ x ∂ρ, 0 ≤ K x) (hKi : Integrable (fun x => K x * f₀ x) ρ) :
    hingeRisk ρ f₀ f₁ ω δ (likelihoodRatioRule f₀ f₁ ω) ≤ hingeRisk ρ f₀ f₁ ω δ K := by
  rw [hingeRisk_likelihoodRatioRule hf₀ hf₁ hi₀ hi₁ hδ, ← integral_const_mul,
    hingeRisk_eq_integral hδ hK hK0 hKi hi₁]
  refine integral_mono_ae ((integrable_min hf₀ hf₁ hi₀ hi₁).const_mul δ)
    (integrable_hingeIntegrand hδ hK hK0 hKi hi₁) ?_
  filter_upwards [hK0, h₀] with x hk ha
  exact min_le_hingeIntegrand hδ ha hk

/-- **Minimizers of the hinge risk agree with the likelihood-ratio rule off ties.** Let `ρ` be a
measure on `Ω`, let `f₀ f₁ : Ω → ℝ` be measurable and `ρ`-integrable with `f₀ ≥ 0` `ρ`-almost
everywhere, and let `ω` and `δ` be reals with `δ > 0`. Let `K : Ω → ℝ` be `ρ`-almost
everywhere measurable with `K ≥ 0` `ρ`-almost everywhere and `x ↦ K x * f₀ x` integrable. If
`hingeRisk ρ f₀ f₁ ω δ K ≤ hingeRisk ρ f₀ f₁ ω δ (likelihoodRatioRule f₀ f₁ ω)`, then for
`ρ`-almost every `x` with `f₀ x ≠ ω * f₁ x`, `min (K x) 1 = likelihoodRatioRule f₀ f₁ ω x`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
theorem ae_min_one_eq_likelihoodRatioRule {ρ : Measure Ω} {f₀ f₁ K : Ω → ℝ} {ω δ : ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (h₀ : ∀ᵐ x ∂ρ, 0 ≤ f₀ x)
    (hi₀ : Integrable f₀ ρ) (hi₁ : Integrable f₁ ρ) (hδ : 0 < δ) (hK : AEMeasurable K ρ)
    (hK0 : ∀ᵐ x ∂ρ, 0 ≤ K x) (hKi : Integrable (fun x => K x * f₀ x) ρ)
    (hle : hingeRisk ρ f₀ f₁ ω δ K ≤ hingeRisk ρ f₀ f₁ ω δ (likelihoodRatioRule f₀ f₁ ω)) :
    ∀ᵐ x ∂ρ, f₀ x ≠ ω * f₁ x → min (K x) 1 = likelihoodRatioRule f₀ f₁ ω x := by
  have hgi := integrable_hingeIntegrand (ω := ω) hδ.le hK hK0 hKi hi₁
  have hmi := (integrable_min (ω := ω) hf₀ hf₁ hi₀ hi₁).const_mul δ
  have hpos : 0 ≤ᵐ[ρ] fun x => (δ * K x * f₀ x + ω * (max 0 (δ - δ * K x) * f₁ x))
      - δ * min (f₀ x) (ω * f₁ x) := by
    filter_upwards [hK0, h₀] with x hk ha
    exact sub_nonneg.2 (min_le_hingeIntegrand hδ.le ha hk)
  have hint : ∫ x, (δ * K x * f₀ x + ω * (max 0 (δ - δ * K x) * f₁ x))
      - δ * min (f₀ x) (ω * f₁ x) ∂ρ = 0 := by
    have h₁ := integral_sub hgi hmi
    rw [← hingeRisk_eq_integral hδ.le hK hK0 hKi hi₁, integral_const_mul,
      ← hingeRisk_likelihoodRatioRule hf₀ hf₁ hi₀ hi₁ hδ.le] at h₁
    have h₂ := integral_nonneg_of_ae hpos
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hpos (hgi.sub hmi)).1 hint
  filter_upwards [hzero, hK0, h₀] with x hx hk ha hne
  refine min_one_eq_likelihoodRatioRule_of_hingeIntegrand_le f₀ f₁ hδ ha hk hne ?_
  have hx' : (δ * K x * f₀ x + ω * (max 0 (δ - δ * K x) * f₁ x))
      - δ * min (f₀ x) (ω * f₁ x) = 0 := hx
  linarith

end

end MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk
