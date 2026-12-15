/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.BrownianMotion.Basic
public import MathlibExt.Probability.SDE.AdditiveNoise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.SDE.UniformPartition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.Survival.CoxHazard

/-!
# Killed additive diffusions

The killing weight is an exponential of a time integral along a continuous path. Its integral
identity needs a measurable bounded rate, not differentiability of that rate. For a compactly
supported twice continuously differentiable test, the backward generator has an integrable
bound through the drift at the origin and its common spatial Lipschitz bound. This requires
no moment assumption on a random initial position.

The expected identity is `killedDynkin_additiveNoiseSolution`. Its proof uses only
fixed-time independent Brownian increments. Each centered mixed or diagonal quadratic
error has a summed second moment tending to zero. A common subsequence allows the
pathwise expansion; the centered linear sums have uniformly bounded second moments,
so their bounded limit also has mean zero.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped NNReal ENNReal Topology Laplacian

namespace MetaMathlibExt.Probability.SDE

open UniformPartition

section Killing

variable {E : Type*} [NormedAddCommGroup E]

/-- Pathwise survival weight for a start at absolute time `a`. Its value at a nonnegative age `u`
is `exp (−∫₀ᵘ k(a + r, x r) dr)`. The use of `toNNReal` extends the integrand to real times. -/
@[expose] noncomputable def killingSurvival (k : ℝ≥0 → E → ℝ) (a : ℝ≥0)
    (x : C(ℝ≥0, E)) (u : ℝ) : ℝ :=
  Real.exp (-(∫ r in (0 : ℝ)..u, k (a + r.toNNReal) (x r.toNNReal)))

/-- Nonnegative killing cannot increase the weight on a forward interval. -/
theorem killingSurvival_le_one {k : ℝ≥0 → E → ℝ} (hk : ∀ t x, 0 ≤ k t x)
    (a : ℝ≥0) (x : C(ℝ≥0, E)) {u : ℝ} (hu : 0 ≤ u) : killingSurvival k a x u ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg hu fun _ _ => hk _ _))

/- The exponential weight is nonnegative even at an age outside the forward interval. -/
lemma killingSurvival_nonneg (k : ℝ≥0 → E → ℝ) (a : ℝ≥0) (x : C(ℝ≥0, E)) (u : ℝ) :
    0 ≤ killingSurvival k a x u := (Real.exp_pos _).le

/- The survival weight is one at the start, including for an arbitrary extended rate. -/
@[simp] lemma killingSurvival_zero (k : ℝ≥0 → E → ℝ) (a : ℝ≥0) (x : C(ℝ≥0, E)) :
    killingSurvival k a x 0 = 1 := by simp [killingSurvival]

/-- Only the path up to age `u` affects the survival factor at that age. -/
theorem killingSurvival_eq_of_eqOn (k : ℝ≥0 → E → ℝ) (a u : ℝ≥0)
    {x y : C(ℝ≥0, E)} (h : ∀ v ≤ u, x v = y v) :
    killingSurvival k a x u = killingSurvival k a y u := by
  unfold killingSurvival
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le u.2
  intro r hr
  change k (a + r.toNNReal) (x r.toNNReal) = k (a + r.toNNReal) (y r.toNNReal)
  rw [h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2.le)]

private lemma intervalIntegrable_of_nonneg_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hn : ∀ t, 0 ≤ f t) (hC : ∀ t, f t ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have hi (u v : ℝ) : IntegrableOn f (Ioc u v) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C <|
      ae_of_all _ fun t => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn t)] using hC t
  exact ⟨hi a b, hi b a⟩

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurable_killingRateAlong {k : ℝ≥0 → E → ℝ}
    (hk : Measurable (Function.uncurry k)) :
    Measurable (fun p : (ℝ≥0 × C(ℝ≥0, E)) × ℝ => k (p.1.1 + p.2.toNNReal)
      (p.1.2 p.2.toNNReal)) := by
  have hE : Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => x.continuous) ContinuousMap.measurable_eval
  have hT : Measurable (fun p : (ℝ≥0 × C(ℝ≥0, E)) × ℝ => p.2.toNNReal) :=
    measurable_real_toNNReal.comp measurable_snd
  exact hk.comp ((measurable_fst.fst.add hT).prodMk
    (hE.comp (hT.prodMk measurable_fst.snd)))

private lemma intervalIntegrable_killingRateAlong {k : ℝ≥0 → E → ℝ}
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (h0 : ∀ t x, 0 ≤ k t x)
    (hC : ∀ t x, k t x ≤ C) (a : ℝ≥0) (x : C(ℝ≥0, E)) (u v : ℝ) :
    IntervalIntegrable (fun r : ℝ => k (a + r.toNNReal) (x r.toNNReal)) volume u v := by
  have hm : Measurable (fun r : ℝ => k (a + r.toNNReal) (x r.toNNReal)) :=
    (measurable_killingRateAlong hk).comp
      ((measurable_const (a := (a, x))).prodMk measurable_id)
  exact intervalIntegrable_of_nonneg_bdd hm (fun r => h0 _ _) (fun r => hC _ _) u v

/-- For a jointly measurable nonnegative bounded killing rate, the survival weight along a
continuous path is continuous in age. -/
theorem continuous_killingSurvival {k : ℝ≥0 → E → ℝ}
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (h0 : ∀ t x, 0 ≤ k t x)
    (hC : ∀ t x, k t x ≤ C) (a : ℝ≥0) (x : C(ℝ≥0, E)) :
    Continuous (killingSurvival k a x) :=
  Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (intervalIntegrable_killingRateAlong hk h0 hC a x) 0).neg

/-- The exponential survival factor solves the scalar integral equation for killing along the
path, for any jointly measurable nonnegative bounded rate. -/
theorem killingSurvival_eq_one_sub_integral {k : ℝ≥0 → E → ℝ}
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (h0 : ∀ t x, 0 ≤ k t x)
    (hC : ∀ t x, k t x ≤ C) (a : ℝ≥0) (x : C(ℝ≥0, E)) (u : ℝ) :
    killingSurvival k a x u = 1 - ∫ r in (0 : ℝ)..u,
      k (a + r.toNNReal) (x r.toNNReal) * killingSurvival k a x r :=
  ProbabilityTheory.exp_neg_integral_eq_one_sub_integral
    (intervalIntegrable_killingRateAlong hk h0 hC a x 0 u)

private lemma measurable_varying_upperIntegral {Y : Type*} [MeasurableSpace Y]
    {f : Y → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : Y × ℝ≥0 => ∫ r in (0 : ℝ)..(p.2 : ℝ), f p.1 r) := by
  let A : (Y × ℝ≥0) × ℝ → ℝ := fun z =>
    if z.2 ∈ Ioc (0 : ℝ) (z.1.2 : ℝ) then f z.1.1 z.2 else 0
  have hval : Measurable (fun z : (Y × ℝ≥0) × ℝ => f z.1.1 z.2) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have hset : MeasurableSet {z : (Y × ℝ≥0) × ℝ | z.2 ∈ Ioc (0 : ℝ) (z.1.2 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst.snd))
  have hA : Measurable A := hval.ite hset measurable_const
  have hI := hA.stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hI.measurable using 1
  funext p
  have he : (fun r => A (p,r)) = (Ioc (0 : ℝ) (p.2 : ℝ)).indicator (f p.1) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (p.2 : ℝ)
    · rw [indicator_of_mem hr]
      exact ite_eq_left hr
    · rw [indicator_of_notMem hr]
      exact ite_eq_right hr
  rw [he, integral_indicator measurableSet_Ioc]
  exact intervalIntegral.integral_of_le p.2.2

/-- At nonnegative ages the survival factor is jointly measurable in the starting time, age,
and continuous path. This uses joint measurability of the rate, with no continuity of the rate. -/
theorem measurable_killingSurvival {k : ℝ≥0 → E → ℝ}
    (hk : Measurable (Function.uncurry k)) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, E) => killingSurvival k p.1 p.2.2 p.2.1) := by
  have hargs : Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, E) => ((p.1, p.2.2), p.2.1)) :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  let r (q : ℝ≥0 × C(ℝ≥0, E)) (u : ℝ) := k (q.1 + u.toNNReal) (q.2 u.toNNReal)
  have hr : Measurable (Function.uncurry r) := measurable_killingRateAlong hk
  have hI := (measurable_varying_upperIntegral (f := r) hr).comp hargs
  exact Real.measurable_exp.comp hI.neg

end Killing

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Backward generator of an additive diffusion with drift `F` and covariance rate `τ` times the
identity. The first term is the derivative of the test applied to the drift. -/
noncomputable def additiveNoiseGenerator (F : ℝ≥0 → E → E) (τ : ℝ)
    (θ : E → ℝ) (t : ℝ≥0) (x : E) : ℝ :=
  fderiv ℝ θ x (F t x) + τ / 2 * Laplacian.laplacian θ x

/-- The first-order term can equivalently be expressed using the gradient. -/
theorem additiveNoiseGenerator_eq_inner (F : ℝ≥0 → E → E) (τ : ℝ)
    (θ : E → ℝ) (t : ℝ≥0) (x : E) :
    additiveNoiseGenerator F τ θ t x =
      inner ℝ (F t x) (gradient θ x) + τ / 2 * Laplacian.laplacian θ x := by
  rw [additiveNoiseGenerator, real_inner_comm (gradient θ x) (F t x), inner_gradient_left]

private lemma continuous_laplacian_of_contDiffTwo {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) :
    Continuous (Laplacian.laplacian θ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hD : Continuous (fun x => iteratedFDeriv ℝ 2 θ x) :=
    hθ.continuous_iteratedFDeriv (by norm_num)
  exact continuous_finsetSum _ fun i _ => by fun_prop

private lemma hasCompactSupport_laplacian {θ : E → ℝ} (hθ : HasCompactSupport θ) :
    HasCompactSupport (Laplacian.laplacian θ) := by
  have hD := hθ.iteratedFDeriv 2 (𝕜 := ℝ)
  apply hD.mono
  intro x hx
  change Laplacian.laplacian θ x ≠ 0 at hx
  change iteratedFDeriv ℝ 2 θ x ≠ 0
  intro h
  apply hx
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, h]

omit [FiniteDimensional ℝ E] in
private lemma compactTest_derivative_bound {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (hs : HasCompactSupport θ) : ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧
      (∀ x, ‖fderiv ℝ θ x‖ ≤ M) ∧ (∀ x, R < ‖x‖ → fderiv ℝ θ x = 0) := by
  have hD := hθ.continuous_fderiv (by norm_num)
  have hsD : HasCompactSupport (fderiv ℝ θ) := hs.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := hD.bounded_above_of_compact_support hsD
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hsD.isBounded
  refine ⟨M, max R 0, (norm_nonneg _).trans (hM 0), le_max_right _ _, hM, ?_⟩
  intro x hx
  by_contra h
  have hm : x ∈ Function.support (fderiv ℝ θ) := h
  have hx' : ‖x‖ ≤ R := by
    have hb := hR (subset_closure hm)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hb
  exact (not_lt_of_ge (hx'.trans (le_max_left _ _))) hx

/-- With a uniform spatial Lipschitz constant, the generator minus a bounded nonnegative killing
rate on a compactly supported `C²` test is bounded by `M‖F t 0‖ + N`, uniformly in space. -/
theorem additiveNoiseGenerator_killed_bound {F : ℝ≥0 → E → E} {k : ℝ≥0 → E → ℝ}
    {τ : ℝ} (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (F t))
    {C : ℝ} (hk0 : ∀ t x, 0 ≤ k t x) (hkC : ∀ t x, k t x ≤ C)
    {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (hs : HasCompactSupport θ) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ ∀ t x,
      |additiveNoiseGenerator F τ θ t x - k t x * θ x| ≤ M * ‖F t 0‖ + N := by
  obtain ⟨M, R, hM, hR, hD, hzero⟩ := compactTest_derivative_bound hθ hs
  obtain ⟨A, hA⟩ := hθ.continuous.bounded_above_of_compact_support hs
  obtain ⟨L, hL⟩ := (continuous_laplacian_of_contDiffTwo hθ).bounded_above_of_compact_support
    (hasCompactSupport_laplacian hs)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hC0 : 0 ≤ C := (hk0 0 0).trans (hkC 0 0)
  refine ⟨M, M * (K : ℝ) * R + |τ / 2| * L + C * A, hM, by positivity, ?_⟩
  intro t x
  have hLθ : |Laplacian.laplacian θ x| ≤ L := by simpa [Real.norm_eq_abs] using hL x
  have hAθ : |θ x| ≤ A := by simpa [Real.norm_eq_abs] using hA x
  have hF : |fderiv ℝ θ x (F t x)| ≤ M * (‖F t 0‖ + (K : ℝ) * R) := by
    by_cases hx : ‖x‖ ≤ R
    · have hd : ‖F t x - F t 0‖ ≤ (K : ℝ) * ‖x‖ := by
        simpa [dist_eq_norm] using (hK t).dist_le_mul x 0
      have hF' : ‖F t x‖ ≤ ‖F t 0‖ + (K : ℝ) * R := by
        calc
          _ ≤ ‖F t 0‖ + ‖F t x - F t 0‖ := by
            simpa [add_comm] using norm_sub_le (F t x - F t 0) (-F t 0)
          _ ≤ _ := add_le_add_right (hd.trans (mul_le_mul_of_nonneg_left hx K.2)) _
      calc
        _ ≤ ‖fderiv ℝ θ x‖ * ‖F t x‖ := by
          simpa only [Real.norm_eq_abs] using (fderiv ℝ θ x).le_opNorm (F t x)
        _ ≤ _ := mul_le_mul (hD x) hF' (norm_nonneg _) hM
    · rw [hzero x (lt_of_not_ge hx), zero_apply, abs_zero]
      positivity
  have hLterm : |τ / 2 * Laplacian.laplacian θ x| ≤ |τ / 2| * L := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hLθ (abs_nonneg _)
  have hkterm : |k t x * θ x| ≤ C * A := by
    rw [abs_mul, abs_of_nonneg (hk0 t x)]
    exact mul_le_mul (hkC t x) hAθ (abs_nonneg _) hC0
  calc
    _ ≤ |fderiv ℝ θ x (F t x)| + |τ / 2 * Laplacian.laplacian θ x| + |k t x * θ x| := by
      rw [additiveNoiseGenerator, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add_left (abs_add_le _ _) _
    _ ≤ M * (‖F t 0‖ + (K : ℝ) * R) + |τ / 2| * L + C * A := by gcongr
    _ = _ := by ring

end Generator

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The backward generator on a `C²` test is jointly measurable in time and state. -/
theorem measurable_additiveNoiseGenerator {F : ℝ≥0 → E → E}
    (hF : Measurable (Function.uncurry F)) (τ : ℝ) {θ : E → ℝ}
    (hθ : ContDiff ℝ 2 θ) : Measurable (Function.uncurry (additiveNoiseGenerator F τ θ)) := by
  have hD := (hθ.continuous_fderiv_apply (by norm_num)).measurable.comp
    (measurable_snd.prodMk hF)
  have hL : Measurable (fun p : ℝ≥0 × E => Laplacian.laplacian θ p.2) :=
    (continuous_laplacian_of_contDiffTwo hθ).measurable.comp measurable_snd
  exact hD.add (hL.const_mul (τ / 2))

/-- The contribution of the killed backward generator at age `r` along the path `x`. Its
absolute time is `a + r`, and times before zero are extended by the age-zero value. -/
@[expose] noncomputable def killedGeneratorAlong (F : ℝ≥0 → E → E) (k : ℝ≥0 → E → ℝ) (τ : ℝ)
    (θ : E → ℝ) (a : ℝ≥0) (x : C(ℝ≥0, E)) (r : ℝ) : ℝ :=
  let y := x r.toNNReal
  let t := a + r.toNNReal
  killingSurvival k a x (r.toNNReal : ℝ) * (additiveNoiseGenerator F τ θ t y - k t y * θ y)

/-- The killed generator along a continuous path is jointly measurable in start, path and age. -/
theorem measurable_killedGeneratorAlong {F : ℝ≥0 → E → E} {k : ℝ≥0 → E → ℝ}
    (hF : Measurable (Function.uncurry F)) (hk : Measurable (Function.uncurry k)) (τ : ℝ)
    {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) :
    Measurable (fun p : (ℝ≥0 × C(ℝ≥0, E)) × ℝ => killedGeneratorAlong F k τ θ p.1.1 p.1.2 p.2) := by
  let T := (ℝ≥0 × C(ℝ≥0, E)) × ℝ
  let u : T → ℝ≥0 := fun p => p.2.toNNReal
  let y : T → E := fun p => p.1.2 (u p)
  have hu : Measurable u := measurable_real_toNNReal.comp measurable_snd
  have hEval : Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => x.continuous) ContinuousMap.measurable_eval
  have hy : Measurable y := hEval.comp (hu.prodMk measurable_fst.snd)
  have hp : Measurable (fun p : T => (p.1.1 + u p, y p)) :=
    (measurable_fst.fst.add hu).prodMk hy
  have hW : Measurable (fun p : T => killingSurvival k p.1.1 p.1.2 (u p : ℝ)) :=
    (measurable_killingSurvival hk).comp
      (measurable_fst.fst.prodMk (hu.prodMk measurable_fst.snd))
  have hG := (measurable_additiveNoiseGenerator hF τ hθ).comp hp
  exact hW.mul (hG.sub ((hk.comp hp).mul (hθ.continuous.measurable.comp hy)))

/-- On a finite time interval the killed generator is integrable jointly in time and any finite
measure on continuous paths. Compact support avoids any moment assumption on that measure. -/
theorem integrable_killedGeneratorAlong_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → C(ℝ≥0, E)} (hX : Measurable X)
    {F : ℝ≥0 → E → E} {k : ℝ≥0 → E → ℝ} (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t))
    (h0 : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 t)
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (hk0 : ∀ t x, 0 ≤ k t x)
    (hkC : ∀ t x, k t x ≤ C) (τ : ℝ) {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (hs : HasCompactSupport θ) (a T : ℝ≥0) :
    Integrable (fun p : ℝ × Ω => killedGeneratorAlong F k τ θ a (X p.2) p.1)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P) := by
  obtain ⟨M, N, _, _, hB⟩ := additiveNoiseGenerator_killed_bound (τ := τ) K hK hk0 hkC hθ hs
  let q (r : ℝ) := M * ‖F (a + r.toNNReal) 0‖ + N
  have hq : IntervalIntegrable q volume 0 T :=
    ((shifted_drift_intervalIntegrable hF K hK h0 a (0 : C(ℝ≥0, E)) 0 T).norm.const_mul M).add
      (intervalIntegrable_const (c := N))
  have hm : Measurable (fun p : ℝ × Ω => killedGeneratorAlong F k τ θ a (X p.2) p.1) :=
    (measurable_killedGeneratorAlong hF hk τ hθ).comp
      ((measurable_const.prodMk (hX.comp measurable_snd)).prodMk measurable_fst)
  refine (hq.1.comp_fst P).mono' hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  dsimp only [killedGeneratorAlong]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (killingSurvival_nonneg k a _ _)]
  calc
    _ ≤ 1 * |additiveNoiseGenerator F τ θ (a + p.1.toNNReal) (X p.2 p.1.toNNReal) -
        k (a + p.1.toNNReal) (X p.2 p.1.toNNReal) * θ (X p.2 p.1.toNNReal)| :=
      mul_le_mul_of_nonneg_right (killingSurvival_le_one hk0 a _ p.1.toNNReal.2) (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hB _ _

/-- The killed generator may be integrated first in age or first over continuous sample paths.
In particular the expected killed generator is interval-integrable in age. -/
theorem intervalIntegral_killedGeneratorAlong_swap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → C(ℝ≥0, E)} (hX : Measurable X)
    {F : ℝ≥0 → E → E} {k : ℝ≥0 → E → ℝ} (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t))
    (h0 : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 t)
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (hk0 : ∀ t x, 0 ≤ k t x)
    (hkC : ∀ t x, k t x ≤ C) (τ : ℝ) {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (hs : HasCompactSupport θ) (a T : ℝ≥0) :
    IntervalIntegrable (fun r => ∫ ω, killedGeneratorAlong F k τ θ a (X ω) r ∂P) volume 0 T ∧
      (∫ r in (0 : ℝ)..(T : ℝ), ∫ ω, killedGeneratorAlong F k τ θ a (X ω) r ∂P) =
        ∫ ω, (∫ r in (0 : ℝ)..(T : ℝ), killedGeneratorAlong F k τ θ a (X ω) r) ∂P := by
  have hT : (0 : ℝ) ≤ (T : ℝ) := T.2
  have hi := integrable_killedGeneratorAlong_prod P hX hF K hK h0 hk hk0 hkC τ hθ hs a T
  constructor
  · rw [intervalIntegrable_iff, uIoc_of_le hT]
    exact hi.integral_prod_left
  · simp only [intervalIntegral.integral_of_le hT]
    exact integral_integral_swap hi

/-- The expected killed test value of the strong solution is jointly measurable in starting time,
age and initial state, for every fixed noise law. -/
theorem measurable_integral_killedTest_additiveNoiseSolution {F : ℝ≥0 → E → E}
    {k : ℝ≥0 → E → ℝ} (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t))
    (h0 : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 t)
    (hk : Measurable (Function.uncurry k)) {θ : E → ℝ} (hθ : Measurable θ)
    (ν : Measure (C(ℝ≥0, E))) [SFinite ν] :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × E => ∫ w,
      let X := additiveNoiseSolution hF K hK h0 p.1 p.2.2 w
      killingSurvival k p.1 X p.2.1 * θ (X p.2.1) ∂ν) := by
  let A := (ℝ≥0 × ℝ≥0 × E) × C(ℝ≥0, E)
  let X : A → C(ℝ≥0, E) := fun p => additiveNoiseSolution hF K hK h0 p.1.1 p.1.2.2 p.2
  have hX : Measurable X := (measurable_additiveNoiseSolution hF K hK h0).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))
  have hW : Measurable (fun p : A => killingSurvival k p.1.1 (X p) p.1.2.1) :=
    (measurable_killingSurvival hk).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hX))
  have hEval : Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => x.continuous) ContinuousMap.measurable_eval
  have hy : Measurable (fun p : A => X p p.1.2.1) :=
    hEval.comp (measurable_fst.snd.fst.prodMk hX)
  exact (hW.mul (hθ.comp hy)).stronglyMeasurable.integral_prod_right'.measurable

end Pairing

section CenteredSums


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A sum of bounded past-measurable weights times centered square-integrable errors is
centered. If each error is measurable by the next grid time, independent of the past at the
current grid time, and has second moment at most `A`, the sum over `n` steps has second moment
at most `n * (C ^ 2 * A)`, where `C` bounds the absolute weights. -/
private lemma integral_centered_weighted_steps (F : Filtration ℝ≥0 mΩ) (u : ℕ → ℝ≥0)
    (hu : Monotone u) (w z : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable[F (u i)] (w i)) (hz : ∀ i, Measurable[F (u (i + 1))] (z i))
    (hi : ∀ i, Indep (MeasurableSpace.comap (z i) inferInstance) (F (u i)) P)
    (hzc : ∀ i, (∫ ω, z i ω ∂P) = 0) (hLp : ∀ i, MemLp (z i) 2 P) {C A : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ i ω, |w i ω| ≤ C)
    (hA : ∀ i, (∫ ω, z i ω ^ 2 ∂P) ≤ A) (n : ℕ) :
    MemLp (fun ω => ∑ i ∈ Finset.range n, w i ω * z i ω) 2 P ∧
    (∫ ω, ∑ i ∈ Finset.range n, w i ω * z i ω ∂P) = 0 ∧
    (∫ ω, (∑ i ∈ Finset.range n, w i ω * z i ω) ^ 2 ∂P) ≤ n * (C ^ 2 * A) := by
  let V (i : ℕ) (ω : Ω) := w i ω * z i ω
  have hm (i : ℕ) : Measurable (V i) :=
    ((hw i).mono (F.le _) le_rfl).mul ((hz i).mono (F.le _) le_rfl)
  have hvLp (i : ℕ) : MemLp (V i) 2 P := by
    apply ((hLp i).const_mul C).of_le (hm i).aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    simp only [V, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC i ω) (abs_nonneg _)
  have hprod (i : ℕ) {Y : Ω → ℝ} (hY : Measurable[F (u i)] Y) :
      IndepFun Y (z i) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (hi i).symm hY.comap_le)
  have hv0 (i : ℕ) : (∫ ω, V i ω ∂P) = 0 := by
    rw [(hprod i (hw i)).integral_fun_mul_eq_mul_integral
      ((hw i).mono (F.le _) le_rfl).aestronglyMeasurable
      ((hz i).mono (F.le _) le_rfl).aestronglyMeasurable, hzc i, mul_zero]
  have hv2 (i : ℕ) : (∫ ω, V i ω ^ 2 ∂P) ≤ C ^ 2 * A := by
    calc
      _ ≤ ∫ ω, C ^ 2 * z i ω ^ 2 ∂P := by
        apply integral_mono (hvLp i).integrable_sq ((hLp i).integrable_sq.const_mul _)
        intro ω
        dsimp only [V]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr ((hC i ω).trans (le_abs_self _))) (sq_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)
  have horth (i j : ℕ) (hij : i < j) : (∫ ω, V i ω * V j ω ∂P) = 0 := by
    let Y (ω : Ω) := V i ω * w j ω
    have hWi : Measurable[F (u j)] (w i) :=
      (hw i).mono (F.mono (hu hij.le)) le_rfl
    have hZi : Measurable[F (u j)] (z i) :=
      (hz i).mono (F.mono (hu hij)) le_rfl
    have hY : Measurable[F (u j)] Y := (hWi.mul hZi).mul (hw j)
    calc
      _ = ∫ ω, Y ω * z j ω ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => by simp only [Y, V]; ring
      _ = 0 := by
        rw [(hprod j hY).integral_fun_mul_eq_mul_integral
          ((hY.mono (F.le _) le_rfl).aestronglyMeasurable)
          ((hz j).mono (F.le _) le_rfl).aestronglyMeasurable, hzc j, mul_zero]
  refine ⟨memLp_finsetSum _ (fun i _ => hvLp i), ?_,
    integral_sq_sum_le_of_orthogonal V hvLp _ hv2 horth n⟩
  change (∫ ω, ∑ i ∈ Finset.range n, V i ω ∂P) = 0
  rw [integral_finsetSum _ (fun i _ => (hvLp i).integrable (by norm_num))]
  exact Finset.sum_eq_zero fun i _ => hv0 i

end CenteredSums

section GaussianMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma brownian_increment_law {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have hl := hB.hasLaw_sub t s
  have hδ : nndist t.1 s.1 = t - s := by
    apply NNReal.eq
    have hh : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    rw [coe_nndist, Real.dist_eq]
    exact (abs_of_nonneg hh).trans (NNReal.coe_sub hst).symm
  change HasLaw (B t - B s) (gaussianReal 0 (t - s)) P
  rwa [hδ] at hl

private lemma gaussian_increment_moments {Y : Ω → ℝ} {δ : ℝ≥0}
    (h : HasLaw Y (gaussianReal 0 δ) P) :
    MemLp Y 2 P ∧ MemLp Y 4 P ∧ (∫ ω, Y ω ∂P) = 0 ∧
      (∫ ω, Y ω ^ 2 ∂P) = δ ∧ (∫ ω, Y ω ^ 4 ∂P) = 3 * (δ : ℝ) ^ 2 := by
  have hl (p : ℝ≥0) : MemLp Y (p : ℝ≥0∞) P := by
    simpa only [Function.id_comp] using h.memLp_comp (memLp_id_gaussianReal p)
  have hm2 : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 δ) = δ := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := δ)
    simpa [variance_eq_integral measurable_id'.aemeasurable] using hv
  refine ⟨hl 2, hl 4, h.integral_eq.trans integral_id_gaussianReal, ?_, ?_⟩
  · simpa only [Function.comp_def] using
      (h.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans hm2
  · simpa only [Function.comp_def] using
      (h.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)).trans
        (integral_pow_four_gaussianReal δ)

variable [IsProbabilityMeasure P]

private lemma centered_gaussian_product {Y Z : Ω → ℝ} {δ : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 δ) P) (hZ : HasLaw Z (gaussianReal 0 δ) P)
    (same : Bool) (heq : same = true → Y = Z) (hind : same = false → IndepFun Y Z P) :
    let X := fun ω => Y ω * Z ω - if same then (δ : ℝ) else 0
    MemLp X 2 P ∧ (∫ ω, X ω ∂P) = 0 ∧ (∫ ω, X ω ^ 2 ∂P) ≤ 2 * (δ : ℝ) ^ 2 := by
  classical
  obtain ⟨hY2, hY4, hYmean, hYs, hYss⟩ := gaussian_increment_moments hY
  obtain ⟨hZ2, _, _, hZs, _⟩ := gaussian_increment_moments hZ
  cases same with
  | false =>
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    let A := fun ω => Y ω ^ 2
    let B := fun ω => Z ω ^ 2
    have hA : AEStronglyMeasurable A P := hY2.integrable_sq.aestronglyMeasurable
    have hB : AEStronglyMeasurable B P := hZ2.integrable_sq.aestronglyMeasurable
    have hI : IndepFun A B P :=
      (hind rfl).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have he : (fun ω => (Y ω * Z ω) ^ 2) = fun ω => A ω * B ω :=
      funext fun ω => mul_pow _ _ _
    refine ⟨?_, ?_, ?_⟩
    · apply (memLp_two_iff_integrable_sq (hY2.aestronglyMeasurable.mul hZ2.aestronglyMeasurable)).2
      change Integrable (fun ω => (Y ω * Z ω) ^ 2) P
      rw [he]
      exact hI.integrable_mul hY2.integrable_sq hZ2.integrable_sq
    · rw [(hind rfl).integral_fun_mul_eq_mul_integral
        hY2.aestronglyMeasurable hZ2.aestronglyMeasurable, hYmean, zero_mul]
    · rw [he, hI.integral_fun_mul_eq_mul_integral hA hB]
      change (∫ ω, Y ω ^ 2 ∂P) * (∫ ω, Z ω ^ 2 ∂P) ≤ _
      rw [hYs, hZs]
      nlinarith only [sq_nonneg (δ : ℝ)]
  | true =>
    simp only [ite_true, ← heq rfl, ← pow_two]
    have h4 : Integrable (fun ω => Y ω ^ 4) P := by
      have hI := (hY4.norm_rpow (by norm_num) (by norm_num)).integrable (by norm_num)
      convert hI using 1
      ext ω
      norm_num [Real.norm_eq_abs, Real.rpow_natCast, ← abs_pow,
        abs_of_nonneg (show 0 ≤ Y ω ^ 4 by positivity)]
    have h2 : MemLp (fun ω => Y ω ^ 2) 2 P := by
      apply (memLp_two_iff_integrable_sq hY2.integrable_sq.aestronglyMeasurable).2
      convert h4 using 1
      ext ω
      ring
    refine ⟨h2.sub (memLp_const _), ?_, ?_⟩
    · rw [integral_sub hY2.integrable_sq (integrable_const _), hYs]
      simp
    · have hP : (fun ω => (Y ω ^ 2 - (δ : ℝ)) ^ 2) =
          fun ω => Y ω ^ 4 - 2 * (δ : ℝ) * Y ω ^ 2 + (δ : ℝ) ^ 2 := by
        ext ω
        ring
      have hh : Integrable (fun ω => 2 * (δ : ℝ) * Y ω ^ 2) P :=
        hY2.integrable_sq.const_mul _
      have hsub : Integrable (fun ω => Y ω ^ 4 - 2 * (δ : ℝ) * Y ω ^ 2) P := h4.sub hh
      rw [hP, integral_add hsub (integrable_const _), integral_sub h4 hh,
        integral_const_mul, hYs, hYss]
      simp
      nlinarith only []

end GaussianMoments

section CoordinateEstimates

private noncomputable def gridAge (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := T * i / n

private lemma gridAge_coe (T : ℝ≥0) (n i : ℕ) : (gridAge T n i : ℝ) = grid T n i := by
  simp only [gridAge, grid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]

private lemma gridAge_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridAge T n) := by
  intro i j hij
  apply NNReal.coe_le_coe.mp
  rw [gridAge_coe, gridAge_coe]
  exact grid_mono T.2 n hij

private lemma gridAge_length (T : ℝ≥0) (n i : ℕ) :
    gridAge T n (i + 1) - gridAge T n i = T / n := by
  apply NNReal.eq
  rw [NNReal.coe_sub (gridAge_mono T n (Nat.le_succ i)), gridAge_coe, gridAge_coe, grid_diff]
  simp only [NNReal.coe_div, NNReal.coe_natCast]

section Estimates

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} (F : Filtration ℝ≥0 mΩ)

private noncomputable def incr (T : ℝ≥0) (n : ℕ) (i : ι) (k : ℕ) (ω : Ω) :=
  B i (gridAge T n (k + 1)) ω - B i (gridAge T n k) ω

omit [IsProbabilityMeasure P] in
private lemma law_incr (hB : ∀ i, IsPreBrownianReal (B i) P) (T : ℝ≥0) (n : ℕ) (i : ι) (k : ℕ) :
    HasLaw (incr (B := B) T n i k) (gaussianReal 0 (T / n)) P := by
  rw [← gridAge_length T n k]
  exact brownian_increment_law (hB i) (gridAge_mono T n (Nat.le_succ k))

private noncomputable def centeredProduct [DecidableEq ι]
    (T : ℝ≥0) (n : ℕ) (i j : ι) (k : ℕ) (ω : Ω) : ℝ :=
  incr (B := B) T n i k ω * incr (B := B) T n j k ω - if i = j then (T : ℝ) / n else 0

private lemma centeredProduct_stats [DecidableEq ι]
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hPair : ∀ s t i j, i ≠ j → IndepFun (fun ω => B i t ω - B i s ω)
      (fun ω => B j t ω - B j s ω) P) (T : ℝ≥0) (n : ℕ) (i j : ι) (k : ℕ) :
    let Z := centeredProduct (B := B) T n i j k
    MemLp Z 2 P ∧ (∫ ω, Z ω ∂P) = 0 ∧
      (∫ ω, Z ω ^ 2 ∂P) ≤ 2 * ((T : ℝ) / n) ^ 2 := by
  dsimp only []
  unfold centeredProduct
  by_cases h : i = j
  · subst j
    have hL := law_incr hB T n i k
    have hh := centered_gaussian_product hL hL true (fun _ => rfl) (by simp)
    simpa only [ite_true, NNReal.coe_div, NNReal.coe_natCast] using hh
  · have hP := hPair (gridAge T n k) (gridAge T n (k + 1)) i j h
    have hh := centered_gaussian_product (law_incr hB T n i k) (law_incr hB T n j k)
      false (by simp) (fun _ => hP)
    simpa only [h, Bool.false_eq_true, ite_false, NNReal.coe_div,
      NNReal.coe_natCast] using hh

variable (hB : ∀ i, IsPreBrownianReal (B i) P) (hAdapt : ∀ i, Adapted F (B i))
  (hInd : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (F s) P)

omit [IsProbabilityMeasure P] in
include hAdapt in
private lemma measurable_step_of_incr (T : ℝ≥0) (n k : ℕ) (i : ι) :
    Measurable[F (gridAge T n (k + 1))] (incr (B := B) T n i k) :=
  (hAdapt i _).sub ((hAdapt i _).mono (F.mono (gridAge_mono T n (Nat.le_succ k))) le_rfl)

omit [IsProbabilityMeasure P] in
include hInd in
private lemma indep_step_of_measurable_incr (T : ℝ≥0) (n k : ℕ) {q : (ι → ℝ) → ℝ}
    (hq : Measurable q) :
    Indep (MeasurableSpace.comap (fun ω => q (fun i => incr (B := B) T n i k ω)) inferInstance)
      (F (gridAge T n k)) P := by
  apply indep_of_indep_of_le_left (hInd _ _ (gridAge_mono T n (Nat.le_succ k)))
  exact (hq.comp (comap_measurable _)).comap_le

include hB hAdapt hInd in
/-- Uniform second-moment bound for the sum of one coordinate's weighted linear increments. -/
private lemma linear_grid_stats (T : ℝ≥0) (n : ℕ) (i : ι) (w : ℕ → Ω → ℝ)
    (hw : ∀ k, Measurable[F (gridAge T n k)] (w k)) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ k ω, |w k ω| ≤ C) :
    let S (ω : Ω) := ∑ k ∈ Finset.range n, w k ω * incr (B := B) T n i k ω
    MemLp S 2 P ∧ (∫ ω, S ω ∂P) = 0 ∧ (∫ ω, S ω ^ 2 ∂P) ≤ C ^ 2 * T := by
  have hstats (k : ℕ) := gaussian_increment_moments (law_incr hB T n i k)
  have hh := integral_centered_weighted_steps F (gridAge T n) (gridAge_mono T n) w
    (incr (B := B) T n i) hw (fun k => measurable_step_of_incr F hAdapt T n k i)
    (fun k => indep_step_of_measurable_incr F hInd T n k (measurable_pi_apply i))
    (fun k => (hstats k).2.2.1) (fun k => (hstats k).1) hC0 hC (fun k => (hstats k).2.2.2.1.le) n
  refine ⟨hh.1, hh.2.1, hh.2.2.trans ?_⟩
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, zero_mul]
    positivity
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    apply le_of_eq
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    field_simp

include hB hAdapt hInd in
/-- Centered diagonal and mixed terms have variances of order `1/n` after summing with
bounded past-measurable weights. -/
private lemma quadratic_grid_stats [DecidableEq ι]
    (hPair : ∀ s t i j, i ≠ j → IndepFun (fun ω => B i t ω - B i s ω)
      (fun ω => B j t ω - B j s ω) P) (T : ℝ≥0) (n : ℕ) (i j : ι) (w : ℕ → Ω → ℝ)
    (hw : ∀ k, Measurable[F (gridAge T n k)] (w k)) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ k ω, |w k ω| ≤ C) :
    let S (ω : Ω) := ∑ k ∈ Finset.range n, w k ω * centeredProduct (B := B) T n i j k ω
    MemLp S 2 P ∧ (∫ ω, S ω ∂P) = 0 ∧ (∫ ω, S ω ^ 2 ∂P) ≤ 2 * C ^ 2 * (T : ℝ) ^ 2 / n := by
  have hz (k : ℕ) : Measurable[F (gridAge T n (k + 1))] (centeredProduct (B := B) T n i j k) :=
    ((measurable_step_of_incr F hAdapt T n k i).mul (measurable_step_of_incr F hAdapt T n k j)).sub
      measurable_const
  have hi (k : ℕ) : Indep (MeasurableSpace.comap (centeredProduct (B := B) T n i j k) inferInstance)
      (F (gridAge T n k)) P := by
    let q (a : ι → ℝ) := a i * a j - if i = j then (T : ℝ) / n else 0
    have hq : Measurable q :=
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).sub measurable_const
    exact indep_step_of_measurable_incr F hInd T n k hq
  have hs (k : ℕ) := centeredProduct_stats hB hPair T n i j k
  have hh := integral_centered_weighted_steps F (gridAge T n) (gridAge_mono T n) w
    (centeredProduct (B := B) T n i j) hw hz hi
    (fun k => (hs k).2.1) (fun k => (hs k).1) hC0 hC (fun k => (hs k).2.2) n
  refine ⟨hh.1, hh.2.1, hh.2.2.trans_eq ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

end Estimates

end CoordinateEstimates

section SummedEstimates

section FiniteSum

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private lemma finite_centered_sq_bound (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P)
    (hz : ∀ i, (∫ ω, f i ω ∂P) = 0) {C : ℝ} (hC : ∀ i, (∫ ω, f i ω ^ 2 ∂P) ≤ C) :
    let S : Ω → ℝ := fun ω => ∑ i, f i ω
    MemLp S 2 P ∧ (∫ ω, S ω ∂P) = 0 ∧ (∫ ω, S ω ^ 2 ∂P) ≤ (Fintype.card ι : ℝ) ^ 2 * C := by
  classical
  let S : Ω → ℝ := fun ω => ∑ i, f i ω
  have hS : MemLp S 2 P := memLp_finsetSum _ (fun i _ => hf i)
  have hi (i : ι) : Integrable (fun ω => f i ω ^ 2) P := (hf i).integrable_sq
  refine ⟨hS, ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hf i).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun i _ => hz i
  · calc
      _ ≤ ∫ ω, (Fintype.card ι : ℝ) * ∑ i, f i ω ^ 2 ∂P := by
        refine integral_mono hS.integrable_sq
          ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
          (fun ω => by
            simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_one, S] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => f i ω))
      _ ≤ (Fintype.card ι : ℝ) * ∑ _i : ι, C := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hC i)) (Nat.cast_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end FiniteSum

private lemma tendstoInMeasure_zero_of_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P) {A : ℝ}
    (hA : ∀ n, 0 < n → (∫ ω, f n ω ^ 2 ∂P) ≤ A / n) :
    TendstoInMeasure P f atTop (0 : Ω → ℝ) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
  have he (n : ℕ) : eLpNorm (f n) 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, f n ω ^ 2 ∂P)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hf n)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      Real.sqrt_eq_rpow, one_div]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (A / n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat A)
  have hlim' := ENNReal.tendsto_ofReal hlim
  simp only [ENNReal.ofReal_zero] at hlim'
  simp only [sub_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [he]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hA n hn))

section Brownian

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ} (F : Filtration ℝ≥0 mΩ)

private noncomputable def linearSum (T : ℝ≥0) (n : ℕ) (w : ι → ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ k ∈ Finset.range n, w i k ω * incr (B := B) T n i k ω

private noncomputable def errorSum [DecidableEq ι] (T : ℝ≥0) (n : ℕ)
    (w : ι × ι → ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : ι × ι, ∑ k ∈ Finset.range n, w i k ω * centeredProduct (B := B) T n i.1 i.2 k ω

variable (hB : ∀ i, IsPreBrownianReal (B i) P) (hAdapt : ∀ i, Adapted F (B i))
  (hInd : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (F s) P)

include hB hAdapt hInd in
private lemma linearSum_stats (T : ℝ≥0) (n : ℕ) (w : ι → ℕ → Ω → ℝ)
    (hw : ∀ i k, Measurable[F (gridAge T n k)] (w i k))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i k ω, |w i k ω| ≤ C) :
    let S := linearSum (B := B) T n w
    MemLp S 2 P ∧ (∫ ω, S ω ∂P) = 0 ∧ (∫ ω, S ω ^ 2 ∂P) ≤
      (Fintype.card ι : ℝ) ^ 2 * (C ^ 2 * T) := by
  let f (i : ι) (ω : Ω) := ∑ k ∈ Finset.range n, w i k ω * incr (B := B) T n i k ω
  have hi (i : ι) := linear_grid_stats F hB hAdapt hInd T n i (w i) (hw i) hC0 (hC i)
  exact finite_centered_sq_bound f (fun i => (hi i).1) (fun i => (hi i).2.1) (fun i => (hi i).2.2)

include hB hAdapt hInd in
private lemma errorSum_tendstoInMeasure [DecidableEq ι]
    (hPair : ∀ s t i j, i ≠ j → IndepFun (fun ω => B i t ω - B i s ω)
      (fun ω => B j t ω - B j s ω) P) (T : ℝ≥0) (w : ℕ → ι × ι → ℕ → Ω → ℝ)
    (hw : ∀ n i k, Measurable[F (gridAge T n k)] (w n i k))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ n i k ω, |w n i k ω| ≤ C) :
    TendstoInMeasure P (fun n => errorSum (B := B) T n (w n)) atTop (0 : Ω → ℝ) := by
  have hi (n : ℕ) (i : ι × ι) := quadratic_grid_stats F hB hAdapt hInd hPair T n i.1 i.2
    (w n i) (hw n i) hC0 (hC n i)
  have hs (n : ℕ) := finite_centered_sq_bound (fun i : ι × ι => fun ω => ∑ k ∈ Finset.range n,
    w n i k ω * centeredProduct (B := B) T n i.1 i.2 k ω)
    (fun i => (hi n i).1) (fun i => (hi n i).2.1) (fun i => (hi n i).2.2)
  apply tendstoInMeasure_zero_of_sq_bound (fun n => (hs n).1)
    (A := (Fintype.card (ι × ι) : ℝ) ^ 2 * (2 * C ^ 2 * (T : ℝ) ^ 2))
  intro n _
  rw [mul_div_assoc]
  exact (hs n).2.2

end Brownian

end SummedEstimates

section ConvergenceOfMeans

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def clip (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma abs_clip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  rw [abs_le]
  exact ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

private lemma clip_eq {R x : ℝ} (h : |x| ≤ R) : clip R x = x := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [clip, min_eq_right hu, max_eq_right hl]

private lemma clip_error {R : ℝ} (hR : 0 < R) (x : ℝ) : |x - clip R x| ≤ x ^ 2 / R := by
  by_cases hx : |x| ≤ R
  · rw [clip_eq hx, sub_self, abs_zero]
    positivity
  · by_cases hneg : x < -R
    · have hh : x ≤ R := by linarith
      rw [clip, min_eq_right hh, max_eq_left hneg.le, abs_of_nonpos (sub_nonpos.mpr hneg.le),
        le_div_iff₀ hR]
      have h₁ : 0 ≤ (-x - R) * (-x) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [h₁, sq_nonneg R]
    · have hxR : R < x := by
        by_contra! h
        exact hx (abs_le.mpr ⟨le_of_not_gt hneg, h⟩)
      rw [clip, min_eq_left hxR.le, max_eq_right (by linarith),
        abs_of_nonneg (sub_nonneg.mpr hxR.le), le_div_iff₀ hR]
      have h₁ : 0 ≤ (x - R) * x := mul_nonneg (by linarith) (by linarith)
      nlinarith only [h₁, sq_nonneg R]

/-- A bounded limit in measure of centered random variables with a common second-moment bound
has mean zero. Clip at a fixed height, use bounded convergence on a subsequence, then send the
clipping height to infinity. -/
private lemma integral_eq_zero_of_tendstoInMeasure_of_bdd_sq {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hlim : TendstoInMeasure P f atTop g)
    (hg : AEStronglyMeasurable g P) {C B : ℝ} (hC : ∀ᵐ ω ∂P, |g ω| ≤ C)
    (hB : ∀ n, (∫ ω, f n ω ^ 2 ∂P) ≤ B) (hz : ∀ n, (∫ ω, f n ω ∂P) = 0) :
    (∫ ω, g ω ∂P) = 0 := by
  obtain ⟨v, _, hv⟩ := hlim.exists_seq_tendsto_ae
  have hgb := Integrable.of_bound hg C (by simpa only [Real.norm_eq_abs] using hC)
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans (hB 0)
  suffices hh : ∀ ε : ℝ, 0 < ε → |∫ ω, g ω ∂P| ≤ ε by
    apply abs_eq_zero.mp
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hh ε hε) (abs_nonneg _)
  intro ε hε
  let R := max C 0 + (B + 1) / ε + 1
  have hRC : C ≤ R := by
    dsimp only [R]
    have h : 0 ≤ (B + 1) / ε := by positivity
    linarith only [le_max_left C 0, h]
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRε : B / R ≤ ε := by
    rw [div_le_iff₀ hR]
    have hR' : B / ε ≤ R := by
      dsimp only [R]
      rw [add_div]
      have h1 : 0 ≤ max C (0 : ℝ) := le_max_right ..
      have h2 : 0 ≤ 1 / ε := by positivity
      linarith only [h1, h2]
    linarith only [(div_le_iff₀ hε).mp hR']
  let G (n : ℕ) (ω : Ω) := clip R (f (v n) ω)
  have hc : Continuous (clip R) := continuous_const.max (continuous_const.min continuous_id)
  have hG (n : ℕ) : AEStronglyMeasurable (G n) P :=
    hc.comp_aestronglyMeasurable (hf (v n)).aestronglyMeasurable
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hv, hC] with ω hω hωC
    have he : clip R (g ω) = g ω := clip_eq (hωC.trans hRC)
    exact he ▸ (hc.continuousAt.tendsto.comp hω)
  have hlimG := tendsto_integral_of_dominated_convergence (fun _ : Ω => R) hG
    (integrable_const R) (fun n => ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using abs_clip_le hR.le (f (v n) ω)) hconv
  have hclose (n : ℕ) : |∫ ω, G n ω ∂P| ≤ ε := by
    have hGin : Integrable (G n) P := Integrable.of_bound (hG n) R <|
      ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using abs_clip_le hR.le (f (v n) ω)
    have hfin := (hf (v n)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hdom : Integrable (fun ω => f (v n) ω ^ 2 / R) P := (hf (v n)).integrable_sq.div_const R
    calc
      _ = |∫ ω, f (v n) ω - G n ω ∂P| := by
        rw [integral_sub hfin hGin, hz, zero_sub, abs_neg]
      _ ≤ ∫ ω, f (v n) ω ^ 2 / R ∂P := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le hdom
        exact ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using clip_error hR (f (v n) ω)
      _ ≤ B / R := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right (hB _) hR.le
      _ ≤ ε := hRε
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlimG) (Eventually.of_forall hclose)

end ConvergenceOfMeans

section BasisExpansion

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma linear_eq_coord_sum (e : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] ℝ) (u : E) :
    L u = ∑ i, L (e i) * e.repr u i := by
  calc
    L u = L (∑ i, e.repr u i • e i) := congrArg L (e.sum_repr u).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma second_eq_coord_sum (e : OrthonormalBasis ι ℝ E) (θ : E → ℝ) (x u v : E) :
    iteratedFDeriv ℝ 2 θ x ![u,v] =
      ∑ i, ∑ j, iteratedFDeriv ℝ 2 θ x ![e i,e j] * e.repr u i * e.repr v j := by
  let H := bilinearIteratedFDerivTwo ℝ θ x
  have he (p q : E) : H p q = iteratedFDeriv ℝ 2 θ x ![p,q] :=
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜 := ℝ) θ x p q
  simp only [← he]
  calc
    H u v = H (∑ i, e.repr u i • e i) (∑ j, e.repr v j • e j) := by
      rw [e.sum_repr, e.sum_repr]
    _ = _ := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      nth_rw 1 [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private lemma norm_sq_eq_coord_sum (e : OrthonormalBasis ι ℝ E) (u : E) :
    ‖u‖ ^ 2 = ∑ i, (e.repr u i) ^ 2 := by
  rw [← e.repr.norm_map u, EuclideanSpace.real_norm_sq_eq]

private lemma abs_deriv_basis_le (e : OrthonormalBasis ι ℝ E) (θ : E → ℝ) (x : E) (i : ι) :
    |fderiv ℝ θ x (e i)| ≤ ‖fderiv ℝ θ x‖ := by
  simpa only [Real.norm_eq_abs, e.orthonormal.norm_eq_one i, mul_one] using
    (fderiv ℝ θ x).le_opNorm (e i)

private lemma abs_second_basis_le (e : OrthonormalBasis ι ℝ E) (θ : E → ℝ) (x : E) (i j : ι) :
    |iteratedFDeriv ℝ 2 θ x ![e i,e j]| ≤ ‖iteratedFDeriv ℝ 2 θ x‖ := by
  have h := (iteratedFDeriv ℝ 2 θ x).le_opNorm ![e i,e j]
  simpa only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    e.orthonormal.norm_eq_one, one_mul, mul_one] using h

end BasisExpansion

section NoiseExpansion

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def pathAge (W : Ω → C(ℝ≥0, E)) (ω : Ω) (r : ℝ) : E := W ω r.toNNReal

private noncomputable def coord (e : OrthonormalBasis ι ℝ E)
    (W : Ω → C(ℝ≥0, E)) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := e.repr (W ω t) i

private noncomputable def scaledPath (τ : ℝ) (W : Ω → C(ℝ≥0, E)) (ω : Ω) (r : ℝ) : E :=
  Real.sqrt τ • pathAge W ω r

private lemma repr_scaled_delta (e : OrthonormalBasis ι ℝ E) (τ : ℝ) (W : Ω → C(ℝ≥0, E))
    (T : ℝ≥0) (n i : ℕ) (k : ι) (ω : Ω) :
    e.repr (stepDelta (scaledPath τ W ω) T n i) k =
      Real.sqrt τ * incr (B := coord e W) T n k i ω := by
  rw [stepDelta, ← gridAge_coe T n i, ← gridAge_coe T n (i + 1)]
  simp [scaledPath, pathAge, incr, coord, ← smul_sub, map_smul, map_sub,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private noncomputable def linCoeff (e : OrthonormalBasis ι ℝ E) (θ : E → ℝ)
    (X : Ω → C(ℝ≥0, E)) (A : Ω → ℝ → ℝ) (τ : ℝ) (T : ℝ≥0) (n : ℕ)
    (i : ι) (k : ℕ) (ω : Ω) : ℝ :=
  A ω (grid T n k) * Real.sqrt τ * fderiv ℝ θ (X ω (gridAge T n k)) (e i)

private noncomputable def quadCoeff (e : OrthonormalBasis ι ℝ E) (θ : E → ℝ)
    (X : Ω → C(ℝ≥0, E)) (A : Ω → ℝ → ℝ) (τ : ℝ) (T : ℝ≥0) (n : ℕ)
    (i : ι × ι) (k : ℕ) (ω : Ω) : ℝ :=
  A ω (grid T n k) * (τ / 2) * iteratedFDeriv ℝ 2 θ (X ω (gridAge T n k)) ![e i.1,e i.2]

private noncomputable def traceGrid (θ : E → ℝ) [FiniteDimensional ℝ E]
    (X : Ω → C(ℝ≥0, E)) (A : Ω → ℝ → ℝ) (τ : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (A ω (grid T n k) * (τ / 2) * Δ θ (X ω (gridAge T n k))) * ((T : ℝ) / n)

private lemma linearNoise_eq_sum (e : OrthonormalBasis ι ℝ E) (θ : E → ℝ)
    (X W : Ω → C(ℝ≥0, E)) (A : Ω → ℝ → ℝ) (τ : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    linearNoise θ (pathAge X ω) (scaledPath τ W ω) (A ω) T n =
      linearSum (B := coord e W) T n (linCoeff e θ X A τ T n) ω := by
  rw [linearNoise, linearSum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [linear_eq_coord_sum e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [repr_scaled_delta]
  simp only [linCoeff, pathAge, ← gridAge_coe T n k, Real.toNNReal_coe]
  ring

private lemma quadraticNoise_eq_error_add_trace [FiniteDimensional ℝ E] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) (θ : E → ℝ) (X W : Ω → C(ℝ≥0, E)) (A : Ω → ℝ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    quadraticNoise θ (pathAge X ω) (scaledPath τ W ω) (A ω) T n =
      errorSum (B := coord e W) T n (quadCoeff e θ X A τ T n) ω + traceGrid θ X A τ T n ω := by
  let q := quadCoeff e θ X A τ T n
  let Y := incr (B := coord e W) T n
  let δ := (T : ℝ) / n
  have htotal (k : ℕ) : A ω (grid T n k) * (1 / 2) *
      iteratedFDeriv ℝ 2 θ (pathAge X ω (grid T n k))
        ![stepDelta (scaledPath τ W ω) T n k,stepDelta (scaledPath τ W ω) T n k] =
        ∑ p : ι × ι, q p k ω * (Y p.1 k ω * Y p.2 k ω) := by
    rw [second_eq_coord_sum e, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [repr_scaled_delta, q, quadCoeff, Y, pathAge, ← gridAge_coe T n k, Real.toNNReal_coe]
    linear_combination (A ω (gridAge T n k) *
      iteratedFDeriv ℝ 2 θ (X ω (gridAge T n k)) ![e i,e j] *
      incr (B := coord e W) T n i k ω * incr (B := coord e W) T n j k ω / 2) * Real.sq_sqrt hτ
  have hdiag (k : ℕ) : (∑ p : ι × ι, q p k ω * (if p.1 = p.2 then δ else 0)) =
      (A ω (grid T n k) * (τ / 2) * Δ θ (X ω (gridAge T n k))) * δ := by
    rw [Fintype.sum_prod_type, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis θ e,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [q, quadCoeff]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [quadraticNoise, errorSum, traceGrid, Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [htotal, ← hdiag, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change q p k ω * (Y p.1 k ω * Y p.2 k ω) =
    q p k ω * (Y p.1 k ω * Y p.2 k ω - (if p.1 = p.2 then δ else 0)) +
      q p k ω * (if p.1 = p.2 then δ else 0)
  ring

private def plainCoeff [DecidableEq ι] (p : ι × ι) (_ : ℕ) (_ : Ω) : ℝ :=
  if p.1 = p.2 then 1 else 0

private lemma noise_variation_eq [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)
    (W : Ω → C(ℝ≥0, E)) {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, ‖stepDelta (scaledPath τ W ω) T n k‖ ^ 2) =
      τ * (errorSum (B := coord e W) T n plainCoeff ω +
        (Fintype.card ι : ℝ) * ((n : ℝ) * ((T : ℝ) / n))) := by
  let δ := (T : ℝ) / n
  have hd (k : ℕ) : (∑ p : ι × ι, plainCoeff p k ω *
      centeredProduct (B := coord e W) T n p.1 p.2 k ω) =
      ∑ i : ι, ((incr (B := coord e W) T n i k ω) ^ 2 - δ) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [plainCoeff, centeredProduct, δ, pow_two]
    · intro j _ hji
      simp [plainCoeff, Ne.symm hji]
    · simp
  have hn (k : ℕ) : ‖stepDelta (scaledPath τ W ω) T n k‖ ^ 2 =
      τ * ∑ i : ι, (incr (B := coord e W) T n i k ω) ^ 2 := by
    rw [norm_sq_eq_coord_sum e, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [repr_scaled_delta, mul_pow, Real.sq_sqrt hτ]
  have herr : errorSum (B := coord e W) T n plainCoeff ω =
      ∑ k ∈ Finset.range n, ∑ i : ι, ((incr (B := coord e W) T n i k ω) ^ 2 - δ) := by
    rw [errorSum, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => hd k)
  simp_rw [hn]
  rw [← Finset.mul_sum, herr]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.card_range, δ]
  ring

end NoiseExpansion

section PathwiseLimit

private lemma intervalIntegrable_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → E →L[ℝ] ℝ} (hL : Continuous L) {v : ℝ → E} {a b : ℝ}
    (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun r => L r (v r)) volume a b := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc.image hL.norm).bddAbove
  have hApp : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hm : AEStronglyMeasurable (fun r => L r (v r)) (volume.restrict (uIoc a b)) :=
    hApp.comp_aestronglyMeasurable (hL.aestronglyMeasurable.prodMk hv.def'.aestronglyMeasurable)
  refine (hv.norm.const_mul M).mono_fun' hm ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with r hr
  exact ((L r).le_opNorm (v r)).trans
    (mul_le_mul_of_nonneg_right (hM ⟨r, uIoc_subset_uIcc hr, rfl⟩) (norm_nonneg _))

private lemma intervalIntegrable_cont_mul {v c : ℝ → ℝ} {a b : ℝ}
    (hc : Continuous c) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun r => c r * v r) volume a b := by
  let L (r : ℝ) := c r • ContinuousLinearMap.id ℝ ℝ
  have hL : Continuous L := hc.smul continuous_const
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
    intervalIntegrable_clm_apply hL hv

private lemma tendsto_riemann_grid {c : ℝ → ℝ} (hc : Continuous c) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, c (grid T n i) * (T / n)) atTop
      (𝓝 (∫ r in (0 : ℝ)..T, c r)) := by
  let L (r : ℝ) := c r • ContinuousLinearMap.id ℝ ℝ
  have hL : Continuous L := hc.smul continuous_const
  have hc' : IntervalIntegrable (fun r => L r (1 : ℝ)) volume 0 T := by
    simpa only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using
      hc.intervalIntegrable (μ := volume) 0 T
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    intervalIntegral.integral_const, grid_diff] using
    tendsto_integral_grid_apply L hL (fun _ => (1 : ℝ)) hT intervalIntegrable_const hc'
      (fun a _ => a) (fun _ _ hab => left_mem_Icc.mpr hab)

section OnceKilled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Samplewise expansion of the killed test. The variance trace is added back in the
approximations, leaving only centered stochastic terms to be controlled in expectation. -/
private lemma killed_analytic_limit {F : ℝ≥0 → E → E} (hF : Measurable (Function.uncurry F))
    (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (F t))
    (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)
    (k : ℝ≥0 → E → ℝ) (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hk0 : ∀ t x, 0 ≤ k t x) (hkC : ∀ t x, k t x ≤ C) (τ : ℝ) (a T : ℝ≥0)
    (X W : C(ℝ≥0, E))
    (hXsde : ∀ u : ℝ≥0, X u = X 0 + Real.sqrt τ • (W u - W 0) +
      ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (X r.toNNReal))
    {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (hs : HasCompactSupport θ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ j, ∑ i ∈ Finset.range (N j),
      ‖stepDelta (fun r => Real.sqrt τ • W r.toNNReal) T (N j) i‖ ^ 2 ≤ M) :
    let A := killingSurvival k a X
    let Xr (r : ℝ) := X r.toNNReal
    let Wr (r : ℝ) := Real.sqrt τ • W r.toNNReal
    Tendsto (fun j => A T * θ (X T) - θ (X 0) -
      (linearNoise θ Xr Wr A T (N j) + quadraticNoise θ Xr Wr A T (N j)) +
        ∑ i ∈ Finset.range (N j), A (grid T (N j) i) * (τ / 2) *
          Δ θ (Xr (grid T (N j) i)) * ((T : ℝ) / N j)) atTop
      (𝓝 (∫ r in (0 : ℝ)..(T : ℝ), killedGeneratorAlong F k τ θ a X r)) := by
  let A := killingSurvival k a X
  let Xr (r : ℝ) := X r.toNNReal
  let Wr (r : ℝ) := Real.sqrt τ • W r.toNNReal
  let f (r : ℝ) := F (a + r.toNNReal) (Xr r)
  let rate (r : ℝ) := k (a + r.toNNReal) (Xr r)
  let l (r : ℝ) := -(rate r * A r)
  let D (r : ℝ) := A r * fderiv ℝ θ (Xr r) (f r)
  let J (r : ℝ) := θ (Xr r) * l r
  let L (r : ℝ) := A r * (τ / 2) * Δ θ (Xr r)
  have hT : (0 : ℝ) ≤ (T : ℝ) := T.2
  have hXr : Continuous Xr := X.continuous.comp continuous_real_toNNReal
  have hWr : Continuous Wr := continuous_const.smul (W.continuous.comp continuous_real_toNNReal)
  have hAc : Continuous A := continuous_killingSurvival hk hk0 hkC a X
  have hAb (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : |A r| ≤ 1 := by
    rw [abs_of_nonneg (killingSurvival_nonneg k a X r)]
    exact killingSurvival_le_one hk0 a X hr.1
  have hf : ∀ u v, IntervalIntegrable f volume u v :=
    shifted_drift_intervalIntegrable hF K hK h0 a X
  have hrate : ∀ u v, IntervalIntegrable rate volume u v :=
    intervalIntegrable_killingRateAlong hk hk0 hkC a X
  have hl (u v : ℝ) : IntervalIntegrable l volume u v := by
    change IntervalIntegrable (-(fun r => rate r * A r)) volume u v
    simpa only [mul_comm] using (intervalIntegrable_cont_mul hAc (hrate u v)).neg
  have hx (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : Xr r = Xr 0 + (Wr r - Wr 0) + primitive f r := by
    have he := hXsde r.toNNReal
    rw [Real.coe_toNNReal r hr.1] at he
    simpa only [Xr, Wr, f, primitive, Real.toNNReal_zero, smul_sub] using he
  have ha (r : ℝ) (_ : r ∈ Icc 0 (T : ℝ)) : A r = A 0 + primitive l r := by
    unfold primitive
    change A r = A 0 + ∫ u in (0 : ℝ)..r, -(rate u * A u)
    rw [intervalIntegral.integral_neg, show A 0 = 1 from killingSurvival_zero k a X,
      ← sub_eq_add_neg]
    exact killingSurvival_eq_one_sub_integral hk hk0 hkC a X r
  have hD : IntervalIntegrable D volume 0 T := by
    let Q (r : ℝ) := A r • fderiv ℝ θ (Xr r)
    have hQ : Continuous Q := hAc.smul ((hθ.continuous_fderiv (by norm_num)).comp hXr)
    simpa only [D, Q, smul_apply, smul_eq_mul] using intervalIntegrable_clm_apply hQ (hf 0 T)
  have hJ : IntervalIntegrable J volume 0 T :=
    intervalIntegrable_cont_mul (hθ.continuous.comp hXr) (hl 0 T)
  have hL : Continuous L := (hAc.mul continuous_const).mul
    ((continuous_laplacian_of_contDiffTwo hθ).comp hXr)
  have hG : (∫ r in (0 : ℝ)..(T : ℝ), killedGeneratorAlong F k τ θ a X r) =
      (∫ r in (0 : ℝ)..(T : ℝ), D r) + (∫ r in (0 : ℝ)..(T : ℝ), J r) +
        ∫ r in (0 : ℝ)..(T : ℝ), L r := by
    rw [← intervalIntegral.integral_add hD hJ,
      ← intervalIntegral.integral_add (hD.add hJ) (hL.intervalIntegrable 0 T)]
    apply intervalIntegral.integral_congr_Ioo_of_le hT
    intro r hr
    simp only [D, J, L, A, l, rate, f, Xr, killedGeneratorAlong, additiveNoiseGenerator,
      Real.coe_toNNReal _ hr.1.le]
    ring
  rw [hG]
  have hPath := tendsto_weighted_grid_remainder hθ hs hT hN hXr hWr hAc hAb hf hl hx ha hD hJ hM hQ
  have hTrace := (tendsto_riemann_grid hL hT).comp hN
  simpa only [Xr, Wr, A, L, Function.comp_apply, grid, Real.toNNReal_coe, Real.toNNReal_zero,
    killingSurvival_zero, one_mul] using hPath.add hTrace

end OnceKilled

end PathwiseLimit

section Adaptedness

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (F : Filtration ℝ≥0 mΩ) {X : Ω → C(ℝ≥0, E)}

private lemma path_measurable_of_adapted (hX : Adapted F (fun t ω => X ω t)) : Measurable X :=
  ContinuousMap.measurable_iff_eval.2 fun t => (hX t).mono (F.le t) le_rfl

private lemma measurable_stopped_path (hX : Adapted F (fun t ω => X ω t)) (t : ℝ≥0) :
    Measurable[F t] (fun ω => truncatePath t (X ω)) := by
  let m : MeasurableSpace Ω := F t
  change Measurable (fun ω => truncatePath t (X ω))
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  simp only [truncatePath_apply]
  exact (hX (min u t)).mono (F.mono (min_le_right u t)) le_rfl

private lemma adapted_killingSurvival (hX : Adapted F (fun t ω => X ω t))
    {k : ℝ≥0 → E → ℝ} (hk : Measurable (Function.uncurry k)) (a : ℝ≥0) :
    Adapted F (fun t ω => killingSurvival k a (X ω) t) := by
  intro t
  have hS : Measurable (fun x : C(ℝ≥0, E) => killingSurvival k a x t) :=
    (measurable_killingSurvival hk).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hh := hS.comp (measurable_stopped_path F hX t)
  convert hh using 1
  funext ω
  apply killingSurvival_eq_of_eqOn
  intro u hu
  rw [truncatePath_apply, min_eq_left hu]

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- An initial value measurable at age zero and adapted continuous noise produce an adapted
solution. The argument uses the stopped noise path, not the full future path. -/
private lemma adapted_additiveNoiseSolution {G : ℝ≥0 → E → E}
    (hG : Measurable (Function.uncurry G)) (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (G t))
    (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => G r.toNNReal 0) volume 0 T)
    (a : ℝ≥0) {x : Ω → E} (hx : Measurable[F 0] x) (hW : Adapted F (fun t ω => X ω t)) :
    Adapted F (fun t ω => additiveNoiseSolution hG K hK h0 a (x ω) (X ω) t) := by
  intro t
  have hm : Measurable[F t] (fun ω => (a, x ω, truncatePath t (X ω))) :=
    measurable_const.prodMk ((hx.mono (F.mono zero_le) le_rfl).prodMk
      (measurable_stopped_path F hW t))
  have hY := (ContinuousMap.measurable_eval t).comp
    ((measurable_additiveNoiseSolution hG K hK h0).comp hm)
  convert hY using 1
  funext ω
  apply additiveNoiseSolution_eq_of_eqOn _ _ _ _ (T := t) _ _ le_rfl
  intro u hu
  rw [truncatePath_apply, min_eq_left hu]

end Adaptedness

section ExpectedIdentity

variable {ι Ω E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma integral_generator_path_abs_le {F : ℝ≥0 → E → E} {k : ℝ≥0 → E → ℝ}
    (hk0 : ∀ t x, 0 ≤ k t x) {τ : ℝ} {θ : E → ℝ} {a T : ℝ≥0} {X : C(ℝ≥0, E)}
    {M N : ℝ} (hBd : ∀ t x, |additiveNoiseGenerator F τ θ t x - k t x * θ x| ≤ M * ‖F t 0‖ + N)
    (hEnv : IntervalIntegrable (fun r : ℝ => M * ‖F (a + r.toNNReal) 0‖ + N) volume 0 T) :
    |∫ r in (0 : ℝ)..(T : ℝ), killedGeneratorAlong F k τ θ a X r| ≤
      ∫ r in (0 : ℝ)..(T : ℝ), M * ‖F (a + r.toNNReal) 0‖ + N := by
  have hT : (0 : ℝ) ≤ (T : ℝ) := T.2
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le hT _ hEnv
  refine ae_of_all _ fun r _ => ?_
  let u := r.toNNReal
  let G := additiveNoiseGenerator F τ θ (a + u) (X u) - k (a + u) (X u) * θ (X u)
  change ‖killingSurvival k a X u * G‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (killingSurvival_nonneg k a X u)]
  calc
    _ ≤ 1 * |G| := mul_le_mul_of_nonneg_right (killingSurvival_le_one hk0 a X u.2) (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hBd _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coord_continuous (e : OrthonormalBasis ι ℝ E) (i : ι) :
    Continuous (fun x : E => e.repr x i) := by
  have hp : Continuous (fun x : EuclideanSpace ℝ ι => x i) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : ι => ℝ) i
  exact hp.comp e.repr.continuous

private lemma linCoeff_measurable (e : OrthonormalBasis ι ℝ E) {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (F : Filtration ℝ≥0 mΩ) {X : Ω → C(ℝ≥0, E)} (hX : Adapted F (fun t ω => X ω t))
    {k : ℝ≥0 → E → ℝ} (hk : Measurable (Function.uncurry k)) (a T : ℝ≥0) (τ : ℝ)
    (n : ℕ) (i : ι) (j : ℕ) :
    Measurable[F (gridAge T n j)]
      (linCoeff e θ X (fun ω => killingSurvival k a (X ω)) τ T n i j) := by
  have hA := adapted_killingSurvival F hX hk a
  have hD : Continuous (fun x => fderiv ℝ θ x (e i)) :=
    (hθ.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  unfold linCoeff
  rw [← gridAge_coe T n j]
  exact ((hA (gridAge T n j)).mul measurable_const).mul (hD.measurable.comp (hX _))

private lemma quadCoeff_measurable (e : OrthonormalBasis ι ℝ E) {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (F : Filtration ℝ≥0 mΩ) {X : Ω → C(ℝ≥0, E)} (hX : Adapted F (fun t ω => X ω t))
    {k : ℝ≥0 → E → ℝ} (hk : Measurable (Function.uncurry k)) (a T : ℝ≥0) (τ : ℝ)
    (n : ℕ) (i : ι × ι) (j : ℕ) :
    Measurable[F (gridAge T n j)]
      (quadCoeff e θ X (fun ω => killingSurvival k a (X ω)) τ T n i j) := by
  have hA := adapted_killingSurvival F hX hk a
  have hH : Continuous (iteratedFDeriv ℝ 2 θ) := hθ.continuous_iteratedFDeriv (by norm_num)
  have hm : Continuous (fun x => iteratedFDeriv ℝ 2 θ x ![e i.1,e i.2]) := by fun_prop
  unfold quadCoeff
  rw [← gridAge_coe T n j]
  exact ((hA (gridAge T n j)).mul measurable_const).mul (hm.measurable.comp (hX _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma killed_grid_ae_subseq (P : Measure Ω)
    (e : OrthonormalBasis ι ℝ E) (W : Ω → C(ℝ≥0, E)) {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ≥0)
    [DecidableEq ι] (Q : ℕ → Ω → ℝ)
    (hQ : TendstoInMeasure P Q atTop (0 : Ω → ℝ))
    (hPlain : TendstoInMeasure P (fun n => errorSum (B := coord e W) T n plainCoeff) atTop
      (0 : Ω → ℝ)) :
    ∃ (N : ℕ → ℕ), StrictMono N ∧ ∀ᵐ ω ∂P,
      Tendsto (fun j => Q (N j) ω) atTop (𝓝 0) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j,
        ∑ i ∈ Finset.range (N j), ‖stepDelta (scaledPath τ W ω) T (N j) i‖ ^ 2 ≤ M := by
  obtain ⟨n₁, hn₁, h₁⟩ := hPlain.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, h₂⟩ := (hQ.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  let N := n₁ ∘ n₂
  have hN : StrictMono N := hn₁.comp hn₂
  refine ⟨N, hN, ?_⟩
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  refine ⟨hω₂, ?_⟩
  have hz : Tendsto (fun j => errorSum (B := coord e W) T (N j) plainCoeff ω) atTop (𝓝 0) :=
    hω₁.comp hn₂.tendsto_atTop
  have hconst : Tendsto (fun _ : ℕ => (Fintype.card ι : ℝ) * (T : ℝ)) atTop
      (𝓝 ((Fintype.card ι : ℝ) * (T : ℝ))) := tendsto_const_nhds
  have hlim := ((hz.add hconst).const_mul τ).congr' (show ∀ᶠ j in atTop,
      τ * (errorSum (B := coord e W) T (N j) plainCoeff ω + (Fintype.card ι : ℝ) * (T : ℝ)) =
        ∑ i ∈ Finset.range (N j), ‖stepDelta (scaledPath τ W ω) T (N j) i‖ ^ 2 from by
    filter_upwards [hN.tendsto_atTop.eventually (eventually_gt_atTop (0 : ℕ))] with j hj
    have hj' : (N j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    rw [noise_variation_eq e W hτ, mul_comm (N j : ℝ), div_mul_cancel₀ _ hj'])
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  exact ⟨max M 0, le_max_right _ _, fun j => (hM ⟨j, rfl⟩).trans (le_max_left _ _)⟩

set_option maxHeartbeats 1000000 in
-- The common-subsequence proof elaborates both coordinate sums and the pathwise limit.
/-- Expected Dynkin identity for a continuous adapted additive diffusion with a bounded
measurable killing rate. The initial state need not have any finite moment. -/
private theorem killedDynkin_of_adapted (P : Measure Ω) [IsProbabilityMeasure P]
    (e : OrthonormalBasis ι ℝ E) (𝒢 : Filtration ℝ≥0 mΩ) (X W : Ω → C(ℝ≥0, E))
    (hX : Adapted 𝒢 (fun t ω => X ω t)) (hW : Adapted 𝒢 (fun t ω => W ω t))
    (hB : ∀ i, IsPreBrownianReal (coord e W i) P)
    (hInd : ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => coord e W i t ω - coord e W i s ω) inferInstance) (𝒢 s) P)
    (hPair : ∀ s t i j, i ≠ j → IndepFun (fun ω => coord e W i t ω - coord e W i s ω)
      (fun ω => coord e W j t ω - coord e W j s ω) P)
    {F : ℝ≥0 → E → E} (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t))
    (h0 : ∀ u : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 u)
    {k : ℝ≥0 → E → ℝ} (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hk0 : ∀ t x, 0 ≤ k t x) (hkC : ∀ t x, k t x ≤ C) {τ : ℝ} (hτ : 0 ≤ τ) (a T : ℝ≥0)
    (hSde : ∀ ω (u : ℝ≥0), X ω u = X ω 0 + Real.sqrt τ • (W ω u - W ω 0) +
      ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (X ω r.toNNReal))
    {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (hs : HasCompactSupport θ) :
    IntervalIntegrable (fun r => ∫ ω, killedGeneratorAlong F k τ θ a (X ω) r ∂P) volume 0 T ∧
      (∫ ω, killingSurvival k a (X ω) T * θ (X ω T) ∂P) =
        (∫ ω, θ (X ω 0) ∂P) +
          ∫ r in (0 : ℝ)..(T : ℝ), ∫ ω, killedGeneratorAlong F k τ θ a (X ω) r ∂P := by
  classical
  let A (ω : Ω) := killingSurvival k a (X ω)
  let B := coord e W
  let L (n : ℕ) := linearSum (B := B) T n (linCoeff e θ X A τ T n)
  let Q (n : ℕ) := errorSum (B := B) T n (quadCoeff e θ X A τ T n)
  let Z (ω : Ω) := A ω T * θ (X ω T) - θ (X ω 0) -
    ∫ r in (0 : ℝ)..(T : ℝ), killedGeneratorAlong F k τ θ a (X ω) r
  have hXM := path_measurable_of_adapted 𝒢 hX
  have hAdapt (i : ι) : Adapted 𝒢 (B i) :=
    fun t => (coord_continuous e i).measurable.comp (hW t)
  have hA0 (ω : Ω) (u : ℝ≥0) : 0 ≤ A ω u := killingSurvival_nonneg k a (X ω) u
  have hA1 (ω : Ω) (u : ℝ≥0) : A ω u ≤ 1 := killingSurvival_le_one hk0 a (X ω) u.2
  obtain ⟨D, _, hD, _, hDb, _⟩ := compactTest_derivative_bound hθ hs
  have hHc : Continuous (iteratedFDeriv ℝ 2 θ) := hθ.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨H, hHb⟩ := hHc.bounded_above_of_compact_support (hs.iteratedFDeriv 2 (𝕜 := ℝ))
  have hH : 0 ≤ H := (norm_nonneg _).trans (hHb 0)
  have hLin (n : ℕ) : MemLp (L n) 2 P ∧ (∫ ω, L n ω ∂P) = 0 ∧
      (∫ ω, L n ω ^ 2 ∂P) ≤ (Fintype.card ι : ℝ) ^ 2 * ((Real.sqrt τ * D) ^ 2 * T) := by
    apply linearSum_stats 𝒢 hB hAdapt hInd T n _ (linCoeff_measurable e hθ 𝒢 hX hk a T τ n)
      (mul_nonneg (Real.sqrt_nonneg τ) hD)
    intro i j ω
    rw [linCoeff, ← gridAge_coe T n j, abs_mul, abs_mul, abs_of_nonneg (hA0 _ _),
      abs_of_nonneg (Real.sqrt_nonneg τ)]
    exact mul_le_mul (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hA1 ω _) (Real.sqrt_nonneg τ))
      ((abs_deriv_basis_le e θ _ i).trans (hDb _)) (abs_nonneg _) (Real.sqrt_nonneg τ)
  have hQuad : TendstoInMeasure P Q atTop (0 : Ω → ℝ) := by
    apply errorSum_tendstoInMeasure 𝒢 hB hAdapt hInd hPair T _
      (fun n => quadCoeff_measurable e hθ 𝒢 hX hk a T τ n) (C := (τ / 2) * H) (by positivity)
    intro n i j ω
    rw [quadCoeff, ← gridAge_coe T n j, abs_mul, abs_mul, abs_of_nonneg (hA0 _ _),
      abs_of_nonneg (by positivity : 0 ≤ τ / 2)]
    exact mul_le_mul (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hA1 ω _) (by positivity : 0 ≤ τ / 2))
      ((abs_second_basis_le e θ _ i.1 i.2).trans (hHb _)) (abs_nonneg _) (by positivity)
  have hPlain : TendstoInMeasure P (fun n => errorSum (B := B) T n plainCoeff) atTop
      (0 : Ω → ℝ) := by
    refine errorSum_tendstoInMeasure 𝒢 hB hAdapt hInd hPair T (fun _ => plainCoeff)
      (fun n i j => ?_) (C := 1) (by norm_num) (fun n i j ω => ?_)
    · exact measurable_const
    · by_cases h : i.1 = i.2 <;> simp [plainCoeff, h]
  obtain ⟨N, hN, hAE⟩ := killed_grid_ae_subseq P e W hτ T Q hQuad hPlain
  have hZlim : ∀ᵐ ω ∂P, Tendsto (fun j => L (N j) ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hAE] with ω hω
    obtain ⟨hωQ, M, hM0, hM⟩ := hω
    have hpath := killed_analytic_limit hF K hK h0 k hk hk0 hkC τ a T (X ω) (W ω)
      (hSde ω) hθ hs hN.tendsto_atTop hM0 hM
    have he (j : ℕ) : (∑ i ∈ Finset.range (N j), A ω (grid T (N j) i) * (τ / 2) *
        Δ θ (pathAge X ω (grid T (N j) i)) * ((T : ℝ) / N j)) =
        traceGrid θ X A τ T (N j) ω := by
      unfold traceGrid
      apply Finset.sum_congr rfl
      intro i _
      rw [pathAge, ← gridAge_coe T (N j) i, Real.toNNReal_coe]
    change Tendsto (fun j => A ω T * θ (X ω T) - θ (X ω 0) -
      (linearNoise θ (pathAge X ω) (scaledPath τ W ω) (A ω) T (N j) +
        quadraticNoise θ (pathAge X ω) (scaledPath τ W ω) (A ω) T (N j)) +
        ∑ i ∈ Finset.range (N j), A ω (grid T (N j) i) * (τ / 2) *
          Δ θ (pathAge X ω (grid T (N j) i)) * ((T : ℝ) / N j)) atTop _ at hpath
    let endDiff := A ω T * θ (X ω T) - θ (X ω 0)
    have hc : Tendsto (fun j => endDiff - (L (N j) ω + Q (N j) ω)) atTop
        (𝓝 (∫ r in (0 : ℝ)..(T : ℝ), killedGeneratorAlong F k τ θ a (X ω) r)) := by
      apply hpath.congr
      intro j
      rw [linearNoise_eq_sum e θ X W A τ T (N j) ω,
        quadraticNoise_eq_error_add_trace e θ X W A hτ T (N j) ω, he j]
      change endDiff - (L (N j) ω + (Q (N j) ω + traceGrid θ X A τ T (N j) ω)) +
        traceGrid θ X A τ T (N j) ω = _
      ring
    have h := ((tendsto_const_nhds (x := endDiff)).sub hc).sub hωQ
    rw [sub_zero] at h
    apply h.congr
    intro j
    ring
  have hSwap := intervalIntegral_killedGeneratorAlong_swap P hXM hF K hK h0 hk hk0 hkC τ hθ hs a T
  have hT : (0 : ℝ) ≤ (T : ℝ) := T.2
  have hI : Integrable (fun ω => ∫ r in (0 : ℝ)..(T : ℝ),
      killedGeneratorAlong F k τ θ a (X ω) r) P := by
    simp only [intervalIntegral.integral_of_le hT]
    have hi := integrable_killedGeneratorAlong_prod P hXM hF K hK h0 hk hk0 hkC τ hθ hs a T
    exact hi.integral_prod_right
  obtain ⟨Bθ, hBθ⟩ := hθ.continuous.bounded_above_of_compact_support hs
  have hb0 (ω : Ω) : |θ (X ω 0)| ≤ Bθ := by simpa only [Real.norm_eq_abs] using hBθ (X ω 0)
  have hbT (ω : Ω) : |A ω T * θ (X ω T)| ≤ Bθ := by
    rw [abs_mul, abs_of_nonneg (hA0 _ _)]
    simpa only [one_mul, Real.norm_eq_abs] using
      (mul_le_mul_of_nonneg_right (hA1 ω T) (abs_nonneg (θ (X ω T)))).trans (by
        rw [one_mul, ← Real.norm_eq_abs]; exact hBθ _)
  have hm0 : Measurable (fun ω => θ (X ω 0)) :=
    hθ.continuous.measurable.comp ((hX 0).mono (𝒢.le _) le_rfl)
  have hmT : Measurable (fun ω => A ω T * θ (X ω T)) :=
    (((adapted_killingSurvival 𝒢 hX hk a) T).mono (𝒢.le _) le_rfl).mul
      (hθ.continuous.measurable.comp ((hX T).mono (𝒢.le _) le_rfl))
  have hi0 : Integrable (fun ω => θ (X ω 0)) P := Integrable.of_bound hm0.aestronglyMeasurable Bθ
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hb0 ω)
  have hiT : Integrable (fun ω => A ω T * θ (X ω T)) P :=
    Integrable.of_bound hmT.aestronglyMeasurable Bθ
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hbT ω)
  obtain ⟨U, V, _, _, hEnv⟩ := additiveNoiseGenerator_killed_bound (τ := τ) K hK hk0 hkC hθ hs
  have hiEnv : IntervalIntegrable (fun r : ℝ => U * ‖F (a + r.toNNReal) 0‖ + V) volume 0 T :=
    ((shifted_drift_intervalIntegrable hF K hK h0 a (0 : C(ℝ≥0, E)) 0 T).norm.const_mul U).add
      intervalIntegrable_const
  have hBound : ∀ᵐ ω ∂P, |Z ω| ≤
      2 * Bθ + ∫ r in (0 : ℝ)..(T : ℝ), U * ‖F (a + r.toNNReal) 0‖ + V := by
    refine ae_of_all _ fun ω => ?_
    apply (abs_sub _ _).trans ?_
    have h₁ := (abs_sub (A ω T * θ (X ω T)) (θ (X ω 0))).trans (add_le_add (hbT ω) (hb0 ω))
    have h₂ := integral_generator_path_abs_le (a := a) (T := T) (X := X ω) hk0 hEnv hiEnv
    linarith only [h₁, h₂]
  have hZint : Integrable Z P := (hiT.sub hi0).sub hI
  have hMean := integral_eq_zero_of_tendstoInMeasure_of_bdd_sq (fun j => (hLin (N j)).1)
    (tendstoInMeasure_of_tendsto_ae (fun j => (hLin (N j)).1.aestronglyMeasurable) hZlim)
    hZint.aestronglyMeasurable hBound (fun j => (hLin (N j)).2.2) (fun j => (hLin (N j)).2.1)
  change (∫ ω, (A ω T * θ (X ω T) - θ (X ω 0)) -
    (∫ r in (0 : ℝ)..(T : ℝ), killedGeneratorAlong F k τ θ a (X ω) r) ∂P) = 0 at hMean
  have hiDiff : Integrable (fun ω => A ω T * θ (X ω T) - θ (X ω 0)) P := hiT.sub hi0
  rw [integral_sub hiDiff hI, integral_sub hiT hi0, ← hSwap.2] at hMean
  exact ⟨hSwap.1, by change (∫ ω, A ω T * θ (X ω T) ∂P) = _; linarith only [hMean]⟩

end ExpectedIdentity

section InitialAndPastFiltration

private lemma map_map_ae {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure X} {f : X → Y} {g : Y → Z} (hf : AEMeasurable f P) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.map_apply_of_aemeasurable hf (hg hs),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs]
  rfl

private lemma independent_arrays_of_independent_pairs {ι X Y Ω : Type*} [Finite ι]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ι → Ω → X} {G : ι → Ω → Y}
    (hpair : iIndepFun (fun i ω => (F i ω, G i ω)) P)
    (hf : ∀ i, AEMeasurable (F i) P) (hg : ∀ i, AEMeasurable (G i) P)
    (hi : ∀ i, IndepFun (F i) (G i) P) :
    IndepFun (fun ω i => F i ω) (fun ω i => G i ω) P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A := fun i => P.map (F i)
  let B := fun i => P.map (G i)
  let e := MeasurableEquiv.arrowProdEquivProdArrow X Y ι
  have ha (i : ι) : IsProbabilityMeasure (A i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i)).mpr inferInstance
  have hb (i : ι) : IsProbabilityMeasure (B i) :=
    (Measure.isProbabilityMeasure_map_iff (hg i)).mpr inferInstance
  have hfpi := (hpair.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).map_fun_eq_pi_map hf
  have hgpi := (hpair.comp (fun _ => Prod.snd) (fun _ => measurable_snd)).map_fun_eq_pi_map hg
  have hpp : P.map (fun ω i => (F i ω, G i ω)) = Measure.pi (fun i => (A i).prod (B i)) := by
    rw [hpair.map_fun_eq_pi_map (fun i => (hf i).prodMk (hg i))]
    congr 1
    funext i
    exact (hi i).map_prod_eq_prod_map_map (hf i) (hg i)
  have hF : AEMeasurable (fun ω i => F i ω) P := aemeasurable_pi_iff.2 hf
  have hG : AEMeasurable (fun ω i => G i ω) P := aemeasurable_pi_iff.2 hg
  refine (indepFun_iff_map_prod_eq_prod_map_map hF hG).2 ?_
  change P.map (e ∘ fun ω i => (F i ω, G i ω)) = _
  rw [← map_map_ae (aemeasurable_pi_iff.2 fun i => (hf i).prodMk (hg i)) e.measurable, hpp]
  exact (measurePreserving_arrowProdEquivProdArrow X Y ι A B).map_eq.trans
    (congrArg₂ Measure.prod hfpi.symm hgpi.symm)

private lemma indepFun_assoc_three {X Y Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hz : AEMeasurable z P)
    (hxyz : IndepFun x (fun ω => (y ω, z ω)) P) (hyz : IndepFun y z P) :
    IndepFun (fun ω => (x ω, y ω)) z P := by
  let A := P.map x
  let B := P.map y
  let C := P.map z
  have hB : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hy).mpr inferInstance
  have hC : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff hz).mpr inferInstance
  let e : (X × Y) × Z ≃ᵐ X × Y × Z := MeasurableEquiv.prodAssoc
  have hall : P.map (fun ω => (x ω, y ω, z ω)) = A.prod (B.prod C) := by
    rw [hxyz.map_prod_eq_prod_map_map hx (hy.prodMk hz), hyz.map_prod_eq_prod_map_map hy hz]
  have hmy : P.map (fun ω => (x ω, y ω)) = A.prod B := by
    have hxy := hxyz.comp measurable_id (measurable_fst : Measurable (Prod.fst : Y × Z → Y))
    exact hxy.map_prod_eq_prod_map_map hx hy
  refine (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy) hz).2 ?_
  rw [hmy, ← (measurePreserving_prodAssoc A B C).symm.map_eq, ← hall]
  exact (map_map_ae (hx.prodMk (hy.prodMk hz)) e.symm.measurable).symm

section Natural

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω}


/-- The real continuous coordinate path in the given orthonormal basis. -/
noncomputable def brownianCoordinatePath (e : OrthonormalBasis ι ℝ E) (i : ι)
    (W : C(ℝ≥0, E)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => e.repr (W t) i, (coord_continuous e i).comp W.continuous⟩

omit [MeasurableSpace E] [BorelSpace E] in
@[simp]
lemma brownianCoordinatePath_apply (e : OrthonormalBasis ι ℝ E) (i : ι)
    (W : C(ℝ≥0, E)) (s : ℝ≥0) : brownianCoordinatePath e i W s = e.repr (W s) i := by
  unfold brownianCoordinatePath
  rfl

/-- Coordinate paths are measurable functions of the vector path. -/
theorem measurable_brownianCoordinatePath (e : OrthonormalBasis ι ℝ E) (i : ι) :
    Measurable (brownianCoordinatePath e i) :=
  ContinuousMap.measurable_iff_eval.2 fun s =>
    (coord_continuous e i).measurable.comp (ContinuousMap.measurable_eval s)

private lemma measurable_coordEval (e : OrthonormalBasis ι ℝ E) (i : ι) (s : ℝ≥0) :
    Measurable (fun W : C(ℝ≥0, E) => e.repr (W s) i) :=
  (coord_continuous e i).measurable.comp (ContinuousMap.measurable_eval s)

private def pastData (e : OrthonormalBasis ι ℝ E) (s : ℝ≥0) (W : C(ℝ≥0, E)) :
    ι → Set.Iic s → ℝ := fun i u => e.repr (W u.1) i

private lemma measurable_pastData (e : OrthonormalBasis ι ℝ E) (s : ℝ≥0) :
    Measurable (pastData e s) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => measurable_coordEval e i u.1

private def increments (e : OrthonormalBasis ι ℝ E) (s t : ℝ≥0) (W : C(ℝ≥0, E)) : ι → ℝ :=
  fun i => e.repr (W t) i - e.repr (W s) i

private lemma measurable_increments (e : OrthonormalBasis ι ℝ E) (s t : ℝ≥0) :
    Measurable (increments e s t) := measurable_pi_iff.2 fun i =>
  (measurable_coordEval e i t).sub (measurable_coordEval e i s)

/-- The initial state and the coordinate evaluations of the noise up to the current age. -/
private def initialNoiseFiltration (e : OrthonormalBasis ι ℝ E) (x : Ω → E) (hx : Measurable x)
    (W : Ω → C(ℝ≥0, E)) (hW : Measurable W) : Filtration ℝ≥0 mΩ where
  seq s := MeasurableSpace.comap (fun ω => (x ω, pastData e s (W ω))) inferInstance
  mono' := by
    intro s t hst
    let r (v : E × (ι → Set.Iic t → ℝ)) : E × (ι → Set.Iic s → ℝ) :=
      (v.1, fun i u => v.2 i ⟨u.1, le_trans u.2 hst⟩)
    have hm : Measurable r := measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 fun u => (measurable_pi_apply _).comp
        ((measurable_pi_apply i).comp measurable_snd))
    change MeasurableSpace.comap (r ∘ fun ω => (x ω, pastData e t (W ω))) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  le' s := (hx.prodMk ((measurable_pastData e s).comp hW)).comap_le

private lemma measurable_initial_filtration (e : OrthonormalBasis ι ℝ E) (x : Ω → E)
    (hx : Measurable x) (W : Ω → C(ℝ≥0, E)) (hW : Measurable W) (s : ℝ≥0) :
    Measurable[initialNoiseFiltration e x hx W hW s] x :=
  measurable_fst.comp (comap_measurable (fun ω => (x ω, pastData e s (W ω))))

private lemma adapted_noise_filtration (e : OrthonormalBasis ι ℝ E) (x : Ω → E)
    (hx : Measurable x) (W : Ω → C(ℝ≥0, E)) (hW : Measurable W) :
    Adapted (initialNoiseFiltration e x hx W hW) (fun s ω => W ω s) := by
  intro s
  let get (p : E × (ι → Set.Iic s → ℝ)) : E :=
    e.repr.symm (WithLp.toLp 2 (fun i => p.2 i ⟨s, le_rfl⟩))
  have hm : Measurable get := e.repr.symm.continuous.measurable.comp
    ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s)).comp
        ((measurable_pi_apply i).comp measurable_snd)))
  have he (ω : Ω) : get (x ω, pastData e s (W ω)) = W ω s := by
    change e.repr.symm (WithLp.toLp 2 (fun i => e.repr (W ω s) i)) = _
    rw [show WithLp.toLp 2 (fun i => e.repr (W ω s) i) = e.repr (W ω s) from rfl]
    exact e.repr.symm_apply_apply _
  have hget : Measurable[initialNoiseFiltration e x hx W hW s]
      (fun ω => get (x ω, pastData e s (W ω))) :=
    hm.comp (comap_measurable (fun ω => (x ω, pastData e s (W ω))))
  simpa only [he] using hget

variable {P : Measure Ω} [IsProbabilityMeasure P]

private lemma indep_increments_past (e : OrthonormalBasis ι ℝ E) (W : Ω → C(ℝ≥0, E))
    (hW : Measurable W) (hc : iIndepFun (fun i ω => brownianCoordinatePath e i (W ω)) P)
    (hB : ∀ i, IsPreBrownianReal (coord e W i) P) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => increments e s t (W ω)) (fun ω => pastData e s (W ω)) P := by
  let z (i : ι) (ω : Ω) := increments e s t (W ω) i
  let y (i : ι) (ω : Ω) := pastData e s (W ω) i
  have hz (i : ι) : Measurable (z i) :=
    (measurable_pi_apply i).comp ((measurable_increments e s t).comp hW)
  have hy (i : ι) : Measurable (y i) :=
    (measurable_pi_apply i).comp ((measurable_pastData e s).comp hW)
  have hpair : iIndepFun (fun i ω => (z i ω, y i ω)) P := by
    let q (w : C(ℝ≥0, ℝ)) := (w t - w s, fun r : Set.Iic s => w r.1)
    have hq : Measurable q := ((ContinuousMap.measurable_eval t).sub
      (ContinuousMap.measurable_eval s)).prodMk
      (measurable_pi_iff.2 fun r => ContinuousMap.measurable_eval r.1)
    exact hc.comp (fun _ => q) (fun _ => hq)
  have hzi (i : ι) : IndepFun (z i) (y i) P := by
    have hi := ((hB i).indepFun_shift s).comp (measurable_pi_apply (t - s)) measurable_id
    have eq₁ : (fun ω => (fun u => coord e W i (s + u) ω - coord e W i s ω) (t - s)) = z i := by
      funext ω
      change coord e W i (s + (t - s)) ω - coord e W i s ω = z i ω
      rw [add_tsub_cancel_of_le hst]
      rfl
    change IndepFun (fun ω => (fun u => coord e W i (s + u) ω - coord e W i s ω) (t - s))
      (y i) P at hi
    rwa [eq₁] at hi
  exact independent_arrays_of_independent_pairs hpair (fun i => (hz i).aemeasurable)
    (fun i => (hy i).aemeasurable) hzi

private lemma indep_increment_filtration (e : OrthonormalBasis ι ℝ E) (x : Ω → E)
    (hx : Measurable x) (W : Ω → C(ℝ≥0, E)) (hW : Measurable W) (hxW : IndepFun x W P)
    (hc : iIndepFun (fun i ω => brownianCoordinatePath e i (W ω)) P)
    (hB : ∀ i, IsPreBrownianReal (coord e W i) P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i => coord e W i t ω - coord e W i s ω) inferInstance)
      (initialNoiseFiltration e x hx W hW s) P := by
  let y (ω : Ω) := pastData e s (W ω)
  let z (ω : Ω) := increments e s t (W ω)
  have hy : Measurable y := (measurable_pastData e s).comp hW
  have hz : Measurable z := (measurable_increments e s t).comp hW
  have hxyz : IndepFun x (fun ω => (y ω, z ω)) P :=
    hxW.comp measurable_id ((measurable_pastData e s).prodMk (measurable_increments e s t))
  have hyz : IndepFun y z P := (indep_increments_past e W hW hc hB hst).symm
  have hi := (indepFun_assoc_three hx.aemeasurable hy.aemeasurable hz.aemeasurable hxyz hyz).symm
  exact (IndepFun_iff_Indep _ _ _).mp hi

omit [IsProbabilityMeasure P] [MeasurableSpace E] [BorelSpace E] in
private lemma indep_coordinate_increments (e : OrthonormalBasis ι ℝ E) (W : Ω → C(ℝ≥0, E))
    (hc : iIndepFun (fun i ω => brownianCoordinatePath e i (W ω)) P) (s t : ℝ≥0)
    {i j : ι} (hij : i ≠ j) :
    IndepFun (fun ω => coord e W i t ω - coord e W i s ω)
      (fun ω => coord e W j t ω - coord e W j s ω) P := by
  let q (w : C(ℝ≥0, ℝ)) := w t - w s
  have hq : Measurable q := (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  exact (hc.indepFun hij).comp hq hq

end Natural

end InitialAndPastFiltration

section StrongSolutionIdentity

variable {ι Ω E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- A diffusion with additive Brownian noise and bounded nonnegative killing satisfies the
expected Dynkin identity. The initial state is independent of the noise and need not have any
moments. The argument uses the filtration of the initial state and the past noise coordinates. -/
theorem killedDynkin_additiveNoiseSolution (P : Measure Ω) [IsProbabilityMeasure P]
    (e : OrthonormalBasis ι ℝ E) (x : Ω → E) (hx : Measurable x)
    (W : Ω → C(ℝ≥0, E)) (hW : Measurable W) (hxW : IndepFun x W P)
    (hc : iIndepFun (fun i ω => brownianCoordinatePath e i (W ω)) P)
    (hB : ∀ i, IsPreBrownianReal (fun t ω => brownianCoordinatePath e i (W ω) t) P)
    {F : ℝ≥0 → E → E} (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t))
    (h0 : ∀ u : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 u)
    {k : ℝ≥0 → E → ℝ} (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hk0 : ∀ t x, 0 ≤ k t x) (hkC : ∀ t x, k t x ≤ C) {τ : ℝ} (hτ : 0 ≤ τ) (a T : ℝ≥0)
    {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (hs : HasCompactSupport θ) :
    let X (ω : Ω) := additiveNoiseSolution hF K hK h0 a (x ω) (Real.sqrt τ • W ω)
    IntervalIntegrable (fun r => ∫ ω, killedGeneratorAlong F k τ θ a (X ω) r ∂P) volume 0 T ∧
      (∫ ω, killingSurvival k a (X ω) T * θ (X ω T) ∂P) =
        (∫ ω, θ (x ω) ∂P) +
          ∫ r in (0 : ℝ)..(T : ℝ), ∫ ω, killedGeneratorAlong F k τ θ a (X ω) r ∂P := by
  let 𝒢 := initialNoiseFiltration e x hx W hW
  let X (ω : Ω) := additiveNoiseSolution hF K hK h0 a (x ω) (Real.sqrt τ • W ω)
  have hWA : Adapted 𝒢 (fun t ω => W ω t) := adapted_noise_filtration e x hx W hW
  have hWA' : Adapted 𝒢 (fun t ω => (Real.sqrt τ • W ω) t) := by
    intro t
    change Measurable[𝒢 t] (fun ω => Real.sqrt τ • W ω t)
    exact measurable_const.smul (hWA t)
  have hX : Adapted 𝒢 (fun t ω => X ω t) :=
    adapted_additiveNoiseSolution 𝒢 hF K hK h0 a
      (measurable_initial_filtration e x hx W hW 0) hWA'
  have hX0 (ω : Ω) : X ω 0 = x ω := additiveNoiseSolution_zero hF K hK h0 a (x ω) _
  have hSde (ω : Ω) (u : ℝ≥0) : X ω u = X ω 0 + Real.sqrt τ • (W ω u - W ω 0) +
      ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (X ω r.toNNReal) := by
    rw [hX0]
    simpa only [X, ContinuousMap.smul_apply, ← smul_sub] using
      additiveNoiseSolution_eq hF K hK h0 a (x ω) (Real.sqrt τ • W ω) u
  have h := killedDynkin_of_adapted P e 𝒢 X W hX hWA hB
    (fun _ _ hst => indep_increment_filtration e x hx W hW hxW hc hB hst)
    (fun s t _ _ hij => indep_coordinate_increments e W hc s t hij)
    hF K hK h0 hk hk0 hkC hτ a T hSde hθ hs
  simpa only [hX0] using h

end StrongSolutionIdentity

end MetaMathlibExt.Probability.SDE
