/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.GaussianDistortionConverse
public import MathlibExt.InformationTheory.ReferenceOutputKL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # The Gaussian reference penalty in a squared-distortion converse -/

namespace InformationTheory

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open MathlibExt.InformationTheory.GaussianDistortionConverse
open MathlibExt.InformationTheory.NormalizedKLTestBound
open MathlibExt.InformationTheory.ReferenceOutputKL

-- Store the reproduction first and the source second, so the reference-output
-- chain rule places the mismatch penalty on the source.
private noncomputable def backwardScore (D v : ℝ≥0) (z : ℝ × ℝ) : ℝ :=
  gaussianTest D v (z.2, z.1)

private theorem measurable_backwardScore (D v : ℝ≥0) : Measurable (backwardScore D v) :=
  (measurable_gaussianTest D v).comp measurable_swap

-- The reference Gaussian cancels the denominator at each fixed reproduction y.
private theorem normalize_row (D v : ℝ≥0) (hD : (0 : ℝ) < D) (hv : (0 : ℝ) < v)
    (y : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (backwardScore D v (y,x))) ∂gaussianReal 0 v) = 1 := by
  have hD0 : D ≠ 0 := by exact_mod_cast hD.ne'
  have hv0 : v ≠ 0 := by exact_mod_cast hv.ne'
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (backwardScore D v (y,x)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_backwardScore D v).comp (measurable_const.prodMk measurable_id)))
  rw [gaussianReal_of_var_ne_zero 0 hv0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) hm]
  calc
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal 0 D (x-y)) := by
      apply lintegral_congr
      intro x
      have hden := gaussianPDFReal_pos 0 v x hv0
      have hnum := gaussianPDFReal_pos 0 D (x-y) hD0
      change ENNReal.ofReal (gaussianPDFReal 0 v x) *
        ENNReal.ofReal (Real.exp (Real.log (gaussianPDFReal 0 D (x-y)) -
          Real.log (gaussianPDFReal 0 v x))) = _
      rw [Real.exp_sub, Real.exp_log hnum, Real.exp_log hden, ← ENNReal.ofReal_mul hden.le]
      congr 1
      field_simp [hden.ne']
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal y D x) := by
      apply lintegral_congr
      intro x
      rw [gaussianPDFReal_sub x y]
      simp
    _ = 1 := lintegral_gaussianPDFReal_eq_one y hD0

private theorem normalize_product (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (D v : ℝ≥0) (hD : (0 : ℝ) < D) (hv : (0 : ℝ) < v) :
    let ν := ρ.prod (gaussianReal 0 v)
    Integrable (fun z => Real.exp (backwardScore D v z)) ν ∧
      (∫ z, Real.exp (backwardScore D v z) ∂ν) = 1 := by
  intro ν
  have hm := Real.measurable_exp.comp (measurable_backwardScore D v)
  have hn : (∫⁻ z, ENNReal.ofReal (Real.exp (backwardScore D v z)) ∂ν) = 1 := by
    dsimp only [ν]
    have hm' : Measurable (fun z => ENNReal.ofReal (Real.exp (backwardScore D v z))) :=
      ENNReal.measurable_ofReal.comp hm
    rw [lintegral_prod _ hm'.aemeasurable]
    simp_rw [normalize_row D v hD hv]
    simp
  have hpos := ae_of_all ν (fun z => (Real.exp_pos (backwardScore D v z)).le)
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hpos, hn]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hpos hm.aestronglyMeasurable, hn]
    rfl

private theorem score_mean (P : ProbabilityMeasure (ℝ × ℝ)) (D v : ℝ≥0)
    (hD : (0 : ℝ) < D) (hv : (0 : ℝ) < v)
    (hx : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (P : Measure (ℝ × ℝ)))
    (hxv : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(P : Measure (ℝ × ℝ))) = v)
    (he : Integrable (fun z : ℝ × ℝ => (z.2-z.1) ^ 2) (P : Measure (ℝ × ℝ))) :
    let e := ∫ z : ℝ × ℝ, (z.2-z.1) ^ 2 ∂(P : Measure (ℝ × ℝ))
    Integrable (backwardScore D v) (P : Measure (ℝ × ℝ)) ∧
      (∫ z, backwardScore D v z ∂(P : Measure (ℝ × ℝ))) =
        Real.log ((v : ℝ) / D) / 2 + ((D : ℝ) - e) / (2 * D) := by
  intro e
  let b := Real.log ((v : ℝ) / D) / 2
  have hf : backwardScore D v = fun z : ℝ × ℝ =>
      b - (z.2-z.1) ^ 2 / (2 * (D : ℝ)) + z.2 ^ 2 / (2 * (v : ℝ)) := by
    funext z
    exact gaussianTest_eq D v hD hv (z.2,z.1)
  have hi : Integrable (fun z : ℝ × ℝ => b - (z.2-z.1)^2/(2*(D:ℝ)))
      (P : Measure (ℝ × ℝ)) := (integrable_const (μ := (P : Measure (ℝ × ℝ))) b).sub
    (he.div_const (2 * (D : ℝ)))
  rw [hf]
  refine ⟨hi.add (hx.div_const _), ?_⟩
  rw [integral_add hi (hx.div_const _),
    integral_sub (integrable_const b) (he.div_const _),
    integral_div (f := fun z : ℝ × ℝ => (z.2 - z.1)^2),
    integral_div (f := fun z : ℝ × ℝ => z.2^2), hxv]
  simp only [integral_const, probReal_univ, one_smul]
  change b - e / (2 * (D : ℝ)) + (v : ℝ) / (2 * (v : ℝ)) =
    b + ((D : ℝ) - e) / (2 * D)
  field_simp [hD.ne', hv.ne']; ring

/-- **Squared-distortion converse with a Gaussian reference penalty.**
In a joint law on `(reconstruction, source)`, suppose the source has positive second moment
`v` and the square error is integrable with mean `e`. For any positive test variance `D`,
the Gaussian log-density test bounds its mean score by the sum of mutual information in nats
and the source KL divergence from `N(0,v)`. When `e ≤ D` this gives the Gaussian benchmark
`max 0 (log(v/D)/2)` with that source penalty. No Gaussian source law or absolute continuity
is assumed; the additive form never subtracts two infinite divergences.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §26.1.2, Theorem 26.3 and its converse proof, pp. 511–512, give the lower
bound for a centered source of variance `v`. The proof here uses the second moment about zero,
retains the actual error term, and allows infinite KL. The Gaussian comparison upper bound
and the asymptotic statement (26.4) are not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem source_gaussian_penalty_converse (P : ProbabilityMeasure (ℝ × ℝ))
    (v D : ℝ≥0) (hv : (0 : ℝ) < v) (hD : (0 : ℝ) < D)
    (hx : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (P : Measure (ℝ × ℝ)))
    (hxv : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(P : Measure (ℝ × ℝ))) = v)
    (he : Integrable (fun z : ℝ × ℝ => (z.2-z.1) ^ 2) (P : Measure (ℝ × ℝ))) :
    let e := ∫ z : ℝ × ℝ, (z.2-z.1) ^ 2 ∂(P : Measure (ℝ × ℝ))
    let b := Real.log ((v : ℝ) / D) / 2
    let rhs := ENNReal.ofReal (Real.log 2) * measureMutualInformation P +
      klDiv ((P : Measure (ℝ × ℝ)).map Prod.snd) (gaussianReal 0 v)
    ENNReal.ofReal (b + ((D : ℝ) - e) / (2 * D)) ≤ rhs ∧
      (e ≤ D → ENNReal.ofReal (max 0 b) ≤ rhs) := by
  intro e b rhs
  let ρ := (P : Measure (ℝ × ℝ)).map Prod.fst
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨hi, hmean⟩ := score_mean P D v hD hv hx hxv he
  obtain ⟨hiν, hnorm⟩ := normalize_product ρ D v hD hv
  have h := ofReal_integral_le_klDiv (P : Measure (ℝ × ℝ)) (ρ.prod (gaussianReal 0 v))
    (measurable_backwardScore D v) hi hiν hnorm
  rw [hmean] at h
  have href :
      klDiv (P : Measure (ℝ × ℝ)) (ρ.prod (gaussianReal 0 v)) = rhs :=
    klDiv_prod_reference_eq_measureMutualInformation_add P (gaussianReal 0 v)
  rw [href] at h
  refine ⟨h, ?_⟩
  intro hbudget
  by_cases hb : 0 ≤ b
  · rw [max_eq_right hb]
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr hbudget) (by positivity)))).trans h
  · rw [max_eq_left (le_of_not_ge hb), ENNReal.ofReal_zero]
    exact zero_le

end InformationTheory
