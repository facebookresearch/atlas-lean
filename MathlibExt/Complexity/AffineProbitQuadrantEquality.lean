/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Set

private lemma mixGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : ℝ) :
    let μ := stdGaussian E; let s := sqrt (1+a^2)
    (μ.prod μ).map (fun z : E × E => (-a/s) • z.1+(1/s) • z.2)=μ := by
  intro μ s; apply Measure.ext_of_charFun; funext t
  have sp : 0<s := sqrt_pos.mpr (by positivity)
  have s2 : s^2=1+a^2 := sq_sqrt (by positivity)
  let P := μ.prod μ
  let f (z : E × E) := (-a/s) • z.1; let g (z : E × E) := (1/s) • z.2
  have ind : IndepFun f g P := indepFun_prod (X := fun x : E => (-a/s) • x)
    (Y := fun x : E => (1/s) • x) (by fun_prop) (by fun_prop)
  have e := congrFun (ind.charFun_map_fun_add_eq_mul (by dsimp [f]; fun_prop)
      (by dsimp [g]; fun_prop)) t
  change charFun (P.map (fun z => f z+g z)) t=_; rw [e,Pi.mul_apply]
  dsimp only [f,g,P,μ]; rw [charFun_map_smul_comp (by fun_prop),charFun_map_smul_comp (by fun_prop),
    measurePreserving_fst.map_eq,measurePreserving_snd.map_eq]
  simp_rw [charFun_stdGaussian,← Complex.exp_add]; congr 1
  have h : (-a/s)^2+(1/s)^2=1 := by field_simp; nlinarith only [s2]
  have eq : ‖(-a/s) • t‖^2+‖(1/s) • t‖^2=‖t‖^2 := by
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← add_mul,h,one_mul]
  norm_cast; linarith only [eq]

private lemma sections {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (A : Set (E × E)) (ha : MeasurableSet A) :
    (∫ z, μ.real (Prod.mk z ⁻¹' A) ∂μ)=(μ.prod μ).real A := by
  rw [← integral_indicator_one ha]
  change _=∫ z,A.indicator (fun _ => (1:ℝ)) z ∂μ.prod μ
  rw [integral_prod _ ((integrable_const 1).indicator ha)]
  apply integral_congr_ae; apply ae_of_all; intro x
  exact (integral_indicator_one (ha.preimage (measurable_const.prodMk measurable_id))).symm

/-- **A common random Gaussian slope rescales every threshold of a joint Gaussian cdf.**
For a finite or countable family of real linear observations of a finite-dimensional
standard Gaussian vector $Z$, write
$Q(b)=P(\forall j,\ L_j Z\le b_j)$. Then $E[Q(a LZ+b)]=Q(b/\sqrt{1+a^2})$ for every
real slope $a$. Taking two unit observations gives the joint probit identity at their
correlation; taking either one gives the matching marginal identity. Singular covariance
is allowed. The cdf inside the expectation uses an independent copy of $Z$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.26(c), p. 375, which asks for equality for the cdfs of
parallel affine forms or their halfspace indicators when 0<ρ<1. The common-slope Gaussian cdf
identity is proved here in threshold coordinates for any countable family of continuous linear
observations, including the joint and marginal cases of the exercise. Neither the full Borell
inequality nor the indicator branch is claimed. -/
theorem affine_probit_quadrant_equality {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Countable J]
    (L : J → E →L[ℝ] ℝ) (a : ℝ) (b : J → ℝ) :
    let μ := stdGaussian E
    let Q := fun t : J → ℝ => μ.real {z | ∀ j,L j z≤t j}
    (∫ z,Q (fun j => a*L j z+b j) ∂μ)=Q (fun j => b j/sqrt (1+a^2)) := by
  intro μ Q; let s := sqrt (1+a^2); have sp : 0<s := sqrt_pos.mpr (by positivity)
  let A : Set (E × E) := {z | ∀ j,L j z.2≤a*L j z.1+b j}
  let U : Set E := {z | ∀ j,L j z≤b j/s}
  have ma : MeasurableSet A := by
    dsimp [A]; simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  have mu : MeasurableSet U := by
    dsimp [U]; simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  let T (z : E × E) := (-a/s) • z.1+(1/s) • z.2
  have pre : T ⁻¹' U=A := by
    ext z; change (∀ j,L j (T z)≤b j/s) ↔ _; apply forall_congr'; intro j
    dsimp only [T]; rw [map_add,map_smul,map_smul]; simp only [smul_eq_mul]
    field_simp; constructor <;> intro h <;> linarith only [h]
  have h : (∫ z,Q (fun j => a*L j z+b j) ∂μ)=(μ.prod μ).real A := sections μ A ma
  rw [h,← pre,measureReal_def,← Measure.map_apply (by dsimp [T]; fun_prop) mu]
  exact congrArg (fun ν : Measure E => (ν U).toReal) (mixGaussian a)

end MathlibExt.Complexity
