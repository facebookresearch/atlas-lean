/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Set

private lemma mixGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : ℝ) :
    let μ := stdGaussian E; let s := sqrt (1+a^2)
    (μ.prod μ).map (fun z : E × E => (-a/s) • z.1+(1/s) • z.2)=μ := by
  intro μ s
  have hT : (fun z : E × E => (-a/s) • z.1+(1/s) • z.2) =
      Prod.snd ∘ ContinuousLinearMap.rotation (arctan a) := by
    funext z
    simp [ContinuousLinearMap.rotation_apply, sin_arctan, cos_arctan, s, neg_div, neg_smul]
  have hR : Measurable (ContinuousLinearMap.rotation (E := E) (arctan a)) :=
    (ContinuousLinearMap.rotation (arctan a)).continuous.measurable
  rw [hT, ← Measure.map_map measurable_snd hR,
    IsGaussian.map_rotation_eq_self integral_id_stdGaussian, measurePreserving_snd.map_eq]

private lemma sections {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (A : Set (E × E)) (ha : MeasurableSet A) :
    (∫ z, μ.real (Prod.mk z ⁻¹' A) ∂μ)=(μ.prod μ).real A := by
  rw [← integral_indicator_one ha]
  change _=∫ z,A.indicator (fun _ => (1:ℝ)) z ∂μ.prod μ
  rw [integral_prod _ ((integrable_const 1).indicator ha)]
  apply integral_congr_ae; apply ae_of_all; intro x
  exact (integral_indicator_one (ha.preimage (measurable_const.prodMk measurable_id))).symm

/-- **A fixed common slope on random Gaussian observations rescales a joint Gaussian cdf.**
Let $Z$ be a standard Gaussian vector in a finite-dimensional real inner product space, let
$(L_j)_{j\in J}$ be any family of continuous linear functionals, and write
$Q(t)=P(\forall j,\ L_j Z\le t_j)$ for thresholds $t\in\mathbb{R}^J$. For a fixed real slope
$a$ and fixed offsets $b\in\mathbb{R}^J$, evaluate $Q$ at the random thresholds
$t_j=a\,L_jZ+b_j$ (the probability in $Q$ being over an independent copy of $Z$); the
expectation over $Z$ of this value is $Q(b/\sqrt{1+a^2})$. The variables $L_jZ$ may have
singular covariance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.26(c), p. 375, for the probit equality that this threshold
identity supports. -/
theorem affine_probit_quadrant_equality {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : J → E →L[ℝ] ℝ) (a : ℝ) (b : J → ℝ) :
    let μ := stdGaussian E
    let Q := fun t : J → ℝ => μ.real {z | ∀ j,L j z≤t j}
    (∫ z,Q (fun j => a*L j z+b j) ∂μ)=Q (fun j => b j/sqrt (1+a^2)) := by
  intro μ Q; let s := sqrt (1+a^2); have sp : 0<s := sqrt_pos.mpr (by positivity)
  let A : Set (E × E) := {z | ∀ j,L j z.2≤a*L j z.1+b j}
  let U : Set E := {z | ∀ j,L j z≤b j/s}
  have ma : MeasurableSet A := by
    refine IsClosed.measurableSet ?_
    dsimp [A]; simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  have mu : MeasurableSet U := by
    refine IsClosed.measurableSet ?_
    dsimp [U]; simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  let T (z : E × E) := (-a/s) • z.1+(1/s) • z.2
  have pre : T ⁻¹' U=A := by
    ext z; change (∀ j,L j (T z)≤b j/s) ↔ _; apply forall_congr'; intro j
    dsimp only [T]; rw [map_add,map_smul,map_smul]; simp only [smul_eq_mul]
    field_simp; constructor <;> intro h <;> linarith only [h]
  have h : (∫ z,Q (fun j => a*L j z+b j) ∂μ)=(μ.prod μ).real A := sections μ A ma
  rw [h,← pre,measureReal_def,← Measure.map_apply (by dsimp [T]; fun_prop) mu]
  exact congrArg (fun ν : Measure E => (ν U).toReal) (mixGaussian a)

end MathlibExt.Complexity
