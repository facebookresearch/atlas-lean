/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
public import Mathlib.Probability.Moments.MGFAnalytic
import all MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Recovering a Gaussian location prior from local posterior means

The observation variance is fixed and positive. The data are the posterior mean as a function
of the observation, not its distribution. All exponential moments of each posterior exist,
including when the prior has no first moment.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped NNReal Topology
namespace ProbabilityTheory.GaussianDenoising

variable {P : Measure ℝ} [IsFiniteMeasure P] [NeZero P] {v : ℝ≥0} [NeZero v]

private abbrev post (P : Measure ℝ) (v : ℝ≥0) [NeZero v] (y : ℝ) := gaussianLocationPosterior P v y
private abbrev density (P : Measure ℝ) (v : ℝ≥0) [NeZero v] := gaussianMixtureDensity P v
private abbrev mean (P : Measure ℝ) (v : ℝ≥0) [NeZero v] := gaussianPosteriorMean P v
private abbrev gain (v : ℝ≥0) (y t : ℝ) := exp (y * t + v * t ^ 2 / 2)

private lemma shift (x y t : ℝ) :
    exp (t * x) * gaussianPDFReal x v y = gain v y t * gaussianPDFReal x v (y + v * t) := by
  have nv : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (NeZero.ne v)
  simp only [gaussianPDFReal, gain, mul_left_comm (exp _) ((√(2 * π * v))⁻¹), ← exp_add]
  congr 2; field_simp; ring

omit [IsFiniteMeasure P] [NeZero P] in
private lemma tilted_integral (h : ℝ → ℝ) (y t : ℝ) :
    (∫ x, h x * exp (t * x) ∂post P v y) =
      gain v y t * (∫ x, h x * gaussianPDFReal x v (y + v * t) ∂P) / density P v y := by
  rw [integral_gaussianLocationPosterior, ← integral_const_mul]; congr 1; congr with x
  rw [mul_assoc, shift]; ring

/-- **Exponential moments of the Gaussian location posterior.** For a finite nonzero prior,
positive observation variance $v$ and any observation $y$, the posterior moment generating
function is finite for every real $t$ and equals $e^{yt+vt^2/2}f(y+vt)/f(y)$, where $f$ is
the marginal density (not necessarily normalized).

Sources:
- D. Guo, Y. Wu, S. Shamai and S. Verdú, [*Estimation in Gaussian Noise*, Proposition 6 and Appendix B, (128)–(131)](https://arxiv.org/pdf/1004.3332#page=19), for existence of all conditional exponential moments without prior moment assumptions.
- B. Efron, [*Tweedie's Formula and Selection Bias*, §2, (2.1)–(2.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3325056/), gives the Gaussian posterior exponential family and its log normalizer. The displayed ratio specializes its exponential tilt; the formulation allows unnormalized finite priors. -/
public theorem posterior_mgf (y t : ℝ) :
    Integrable (fun x : ℝ ↦ exp (t * x)) (gaussianLocationPosterior P v y) ∧
    mgf id (gaussianLocationPosterior P v y) t =
      exp (y * t + v * t ^ 2 / 2) * gaussianMixtureDensity P v (y + v * t) /
        gaussianMixtureDensity P v y := by
  have eq := tilted_integral (P := P) (v := v) (fun _ ↦ 1) y t
  simp only [one_mul] at eq
  refine ⟨Integrable.of_integral_ne_zero ?_, eq⟩
  rw [eq]; exact (div_pos (mul_pos (exp_pos _) (gaussianMixtureDensity_pos P _))
    (gaussianMixtureDensity_pos P _)).ne'

private lemma interior_all (y t : ℝ) : t ∈ interior (integrableExpSet id (post P v y)) := by
  have e : integrableExpSet id (post P v y) = univ := eq_univ_of_forall fun s ↦
    (posterior_mgf (P := P) (v := v) y s).1
  simp [e]

-- Exponential tilting at the observation y changes the posterior to the one at y + v * t.
private lemma deriv_K (y : ℝ) :
    deriv (cgf id (post P v y)) = fun t ↦ mean P v (y + v * t) := by
  funext t; rw [deriv_cgf (interior_all (P := P) (v := v) y t)]
  simp only [id_eq]; rw [tilted_integral (h := fun x ↦ x) y t, (posterior_mgf y t).2]
  change _ = (∫ x, x * gaussianPDFReal x v (y + v * t) ∂P) / density P v (y + v * t)
  have h₁ := (gaussianMixtureDensity_pos P (v := v) y).ne'
  have h₂ := (gaussianMixtureDensity_pos P (v := v) (y + v * t)).ne'
  unfold gain; field_simp [h₁, h₂, (exp_pos _).ne']

private lemma analytic_K (y : ℝ) (t : ℝ) : AnalyticAt ℝ (cgf id (post P v y)) t :=
  analyticAt_cgf (interior_all y t)

/-- **Real analyticity of the Gaussian posterior mean.** With positive noise variance, the
posterior mean under a finite nonzero prior on the real line is real analytic at every
observation. No integrability of the location under the prior is assumed.

Source: Dytso, Poor and Shamai, *A General Derivative Identity for the Conditional Mean
Estimator in Gaussian Noise and Some Applications*,
[§VIII, Lemma 2](https://arxiv.org/pdf/2104.01883v1#page=18), for the scalar conditional
moments under probability priors. The statement here includes nonnormalized finite priors. -/
public theorem analyticAt_posteriorMean (x : ℝ) : AnalyticAt ℝ (gaussianPosteriorMean P v) x := by
  have e : mean P v = (deriv (cgf id (post P v 0))) ∘ (fun s : ℝ ↦ s / v) := by
    funext s; rw [Function.comp_apply, deriv_K]; simp only [zero_add]; congr 1
    field_simp [NNReal.coe_ne_zero.2 (NeZero.ne v)]
  change AnalyticAt ℝ (mean P v) x; rw [e]
  have a : AnalyticAt ℝ (fun s : ℝ ↦ s / v) x :=
    analyticAt_id.div analyticAt_const (NNReal.coe_ne_zero.2 (NeZero.ne v))
  exact AnalyticAt.comp (f := fun s : ℝ ↦ s / v) ((analytic_K (P := P) (v := v) 0 (x / v)).deriv) a

/-- **Posterior cumulants from the denoising curve.** At observation $y$, posterior cumulant
$n+1$ (derivative of order $n+1$ of the posterior log moment generating function at zero)
is $v^n$ times the $n$th derivative of the posterior mean at $y$. The prior is finite and
nonzero, the observation variance $v$ is positive, and $n=0$ is included. No prior moment
assumption is required.

Source: Dytso, Poor and Shamai, *A General Derivative Identity for the Conditional Mean
Estimator in Gaussian Noise and Some Applications*,
[§VI-A, Proposition 7, (66)](https://arxiv.org/pdf/2104.01883v1#page=10), in the scalar
Gaussian channel with noise variance $v$. Finite nonzero priors are allowed here. -/
public theorem posterior_cumulant (y : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (cgf id (gaussianLocationPosterior P v y)) 0 =
      (v : ℝ) ^ n * iteratedDeriv n (gaussianPosteriorMean P v) y := by
  have smooth : ContDiff ℝ n (fun s ↦ mean P v (y + s)) := contDiff_iff_contDiffAt.2 fun x ↦
    ((analyticAt_posteriorMean (P := P) (v := v) (y + x)).comp (by fun_prop)).contDiffAt
  rw [iteratedDeriv_succ', deriv_K]
  change iteratedDeriv n (fun t : ℝ ↦ (fun s ↦ mean P v (y + s)) ((v : ℝ) * t)) 0 = _
  rw [iteratedDeriv_comp_const_mul smooth, iteratedDeriv_comp_const_add]; simp

private lemma post_eq_of_mean {Q : Measure ℝ} [IsFiniteMeasure Q] [NeZero Q]
    (h : mean P v = mean Q v) (y : ℝ) : post P v y = post Q v y := by
  have K : cgf id (post P v y) = cgf id (post Q v y) := by
    apply (eqOn_univ _ _).1
    exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun x _ ↦ (analytic_K y x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (analytic_K y x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [deriv_K, deriv_K, h]) (mem_univ 0) (by simp)
  have M : mgf id (post P v y) = mgf id (post Q v y) := by
    funext t; rw [← exp_cgf (X := id) (posterior_mgf (P := P) (v := v) y t).1,
      ← exp_cgf (X := id) (posterior_mgf (P := Q) (v := v) y t).1, K]
  apply Measure.ext_of_complexMGF_id_eq; funext z
  exact eqOn_complexMGF_of_mgf M (interior_all y z.re)

-- Undoing the likelihood tilt recovers the prior up to total mass.
private lemma invert (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P] (v : ℝ≥0) [NeZero v] (y : ℝ) :
    (post P v y).tilted (-(fun x ↦ log (gaussianPDFReal x v y))) = (P univ)⁻¹ • P := by
  exact tilted_neg_same' (kernel_integrable P v y)

/-- **Local identification of a prior from Gaussian posterior means.** Suppose two finite
nonzero priors use the same positive noise variance. If their posterior means agree at
points accumulating at one finite real observation, their normalized prior measures are
equal. In particular the priors themselves agree when both have mass one.

Sources:
- Y. Wu and S. Verdú, [*Functional Properties of Minimum Mean-Square Error and Mutual Information*, Theorem 2, Appendix B, (127)–(138)](http://www.stat.yale.edu/~yw562/reprints/mmse_functional.pdf#page=9), for injectivity from almost-everywhere equality of the Gaussian channel's optimal estimators.
- A. Dytso, H. V. Poor and S. Shamai, [*A General Derivative Identity for the Conditional Mean Estimator in Gaussian Noise and Some Applications*, Theorem 2, (43), and §VIII, Lemma 2](https://arxiv.org/pdf/2104.01883v1#page=7), for global identification and real analyticity. Here an accumulating agreement set suffices and only normalized finite priors are identified. -/
public theorem normalized_prior_eq_of_frequently_posteriorMean_eq {Q : Measure ℝ}
    [IsFiniteMeasure Q] [NeZero Q] (y : ℝ)
    (h : ∃ᶠ x in 𝓝[≠] y, gaussianPosteriorMean P v x = gaussianPosteriorMean Q v x) :
    (P univ)⁻¹ • P = (Q univ)⁻¹ • Q := by
  have e := AnalyticOnNhd.eq_of_frequently_eq (fun x _ ↦ analyticAt_posteriorMean x)
    (fun x _ ↦ analyticAt_posteriorMean x) h
  rw [← invert P v y, ← invert Q v y, post_eq_of_mean e y]

/-- **A single posterior-mean Taylor series identifies the prior.** For probability measures
on the real line and a fixed positive observation variance, the prior measures are equal
if and only if all derivatives of the posterior mean, including order zero, agree at one
specified observation $y$.

Sources:
- A. Dytso, H. V. Poor and S. Shamai, [*A General Derivative Identity for the Conditional Mean Estimator in Gaussian Noise and Some Applications*, Theorems 2 and 6, (43) and (152)–(154)](https://arxiv.org/pdf/2104.01883v1#page=19), for global identification and the local Taylor expansion.
- H. Manor and T. Michaeli, [*On the Posterior Distribution in Denoising*, §3, Theorem 1 and the discussion after (4)](https://arxiv.org/pdf/2309.13598v2#page=3), for recovery of posterior moments from derivatives at one input and of the posterior when its moments determine it. Here the identified object is the prior. -/
public theorem prior_eq_iff_posteriorMean_derivatives_eq (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (v : ℝ≥0) [NeZero v] (y : ℝ) :
    P = Q ↔ ∀ n, iteratedDeriv n (gaussianPosteriorMean P v) y =
      iteratedDeriv n (gaussianPosteriorMean Q v) y := by
  constructor
  · rintro rfl n; rfl
  · intro h
    have p := (analyticAt_posteriorMean (P := P) (v := v) y).hasFPowerSeriesAt.eventually_hasSum_sub
    have q := (analyticAt_posteriorMean (P := Q) (v := v) y).hasFPowerSeriesAt.eventually_hasSum_sub
    have e : gaussianPosteriorMean P v =ᶠ[𝓝 y] gaussianPosteriorMean Q v := by
      filter_upwards [p, q] with z hz hz'; simp only [h] at hz; exact hz.unique hz'
    simpa using normalized_prior_eq_of_frequently_posteriorMean_eq y
      (e.filter_mono nhdsWithin_le_nhds).frequently

omit [NeZero P] in
private lemma integrable_density : Integrable (density P v) := by
  let f (p : ℝ × ℝ) := gaussianPDFReal p.1 v p.2
  have hf : Integrable f (P.prod volume) := by
    refine (integrable_prod_iff (by dsimp [f]; fun_prop)).2 ⟨ae_of_all _ fun m ↦
      integrable_gaussianPDFReal m v, ?_⟩
    simpa only [f, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      integral_gaussianPDFReal_eq_one _ (NeZero.ne v)] using (integrable_const (μ := P) (1 : ℝ))
  exact hf.integral_prod_right

private lemma affine_slope {a b : ℝ} (e : mean P v = fun z ↦ a * z + b) : 0 ≤ a ∧ a < 1 := by
  have hv := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (NeZero.ne v))
  have d (x : ℝ) : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  constructor
  · have C := posterior_cumulant (P := P) (v := v) 0 1
    rw [iteratedDeriv_one, show gaussianPosteriorMean P v = _ from e, (d 0).deriv, pow_one] at C
    rw [← mul_nonneg_iff_of_pos_left hv, ← C, ← variance_tilted_mul (interior_all 0 0)]
    exact variance_nonneg _ _
  -- A slope of at least one would force the symmetrized marginal density to dominate
  -- a positive constant on the real line, contradicting integrability.
  · let L (x : ℝ) := log (density P v x)
    let q (x : ℝ) := ((a - 1) * x ^ 2 / 2 + b * x) / v
    have ld (x : ℝ) : HasDerivAt L (deriv L x) x :=
      ((hasDerivAt_gaussianMixtureDensity P (v := v) x).log
        (gaussianMixtureDensity_pos P x).ne').differentiableAt.hasDerivAt
    have dq (x : ℝ) : HasDerivAt q (((a - 1) * x + b) / v) x := by
      convert (((((hasDerivAt_pow 2 x).const_mul (a - 1)).div_const 2).add
        ((hasDerivAt_id x).const_mul b)).div_const (v : ℝ)) using 1 <;> simp <;> ring
    have val (x : ℝ) : L x - q x = L 0 := by
      have z (u : ℝ) : deriv L u = ((a - 1) * u + b) / v := by
        have t := gaussianPosteriorMean_eq_add_mul_deriv_log P (v := v) u
        change mean P v u = u + (v : ℝ) * deriv L u at t
        rw [e] at t; apply (eq_div_iff hv.ne').2; linarith
      have c := is_const_of_deriv_eq_zero (fun u ↦ ((ld u).sub (dq u)).differentiableAt)
        (fun u ↦ by rw [((ld u).sub (dq u)).deriv, z, sub_self]) x 0
      simpa [q] using c
    by_contra! ha
    have low (x : ℝ) : density P v 0 ≤ density P v x + density P v (-x) := by
      have p (z : ℝ) := gaussianMixtureDensity_pos P (v := v) z
      have : 0 ≤ q x + q (-x) := by
        have eq : q x + q (-x) = (a - 1) * x ^ 2 / v := by dsimp [q]; ring
        rw [eq]; positivity
      have or : L 0 ≤ L x ∨ L 0 ≤ L (-x) := by
        by_contra! h; linarith [val x, val (-x)]
      rcases or with h | h
      · exact (Real.log_le_log_iff (p 0) (p x)).1 h |>.trans (le_add_of_nonneg_right (p _).le)
      · exact (Real.log_le_log_iff (p 0) (p (-x))).1 h |>.trans (le_add_of_nonneg_left (p _).le)
    have hi := integrable_density (P := P) (v := v)
    have hc : Integrable (fun _ : ℝ ↦ density P v 0) := (hi.add hi.comp_neg).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by
        simpa only [Pi.add_apply, density, Real.norm_eq_abs,
          abs_of_pos (gaussianMixtureDensity_pos P _)] using low x)
    have := (integrable_const_iff_isFiniteMeasure
      (gaussianMixtureDensity_pos P (v := v) 0).ne').1 hc
    simpa using (measure_ne_top (volume : Measure ℝ) univ)

private lemma gaussian_mean (m : ℝ) (A : ℝ≥0) (x : ℝ) :
    mean (gaussianReal m A) v x = m + (A : ℝ) / (A + v) * (x - m) := by
  have den : density (gaussianReal m A) v = fun s ↦ density (gaussianReal 0 A) v (s - m) := by
    funext s; unfold density gaussianMixtureDensity
    rw [← show (gaussianReal 0 A).map (fun z ↦ z + m) = gaussianReal m A by
      simpa using gaussianReal_map_add_const (μ := 0) (v := A) m,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [gaussianPDFReal_sub]
  let L (z : ℝ) := log (density (gaussianReal 0 A) v z)
  have h := gaussianPosteriorMean_eq_add_mul_deriv_log (gaussianReal m A) (v := v) x
  have he := gaussianPosteriorMean_eq_add_mul_deriv_log (gaussianReal 0 A) (v := v) (x - m)
  rw [gaussianPosteriorMean_gaussianReal] at he
  change mean (gaussianReal m A) v x = x + v * deriv (fun s ↦ log (density _ v s)) x at h
  rw [den] at h; change _ = x + v * deriv (fun s ↦ L (s - m)) x at h
  rw [deriv_comp_sub_const] at h
  change _ = x - m + v * deriv L (x - m) at he
  linarith

/-- **Rigidity of an affine Gaussian posterior mean.** Fix positive noise variance $v$. For a
probability prior, the posterior mean agrees with $ax+b$ on a set accumulating at one
finite point exactly when $0\le a<1$ and the prior is Gaussian with mean $b/(1-a)$ and
variance $va/(1-a)$. The endpoint $a=0$ gives a point mass; $a=1$ is impossible.

Source: W. Alghamdi and F. P. Calmon, [*Polynomial Approximations of Conditional Expectations
in Scalar Gaussian Channels*, Theorem 1 and (39)–(41), pp. 5, 7–8](https://arxiv.org/pdf/2102.05970v1#page=7),
for the global affine and constant cases, the allowed slopes, and the Gaussian parameters at
unit noise variance for integrable inputs. Here the noise variance is arbitrary but known,
and local agreement suffices without any prior moment assumption. -/
public theorem frequently_posteriorMean_affine_iff (P : Measure ℝ) [IsProbabilityMeasure P]
    (v : ℝ≥0) [NeZero v] (y a b : ℝ) :
    (∃ᶠ x in 𝓝[≠] y, gaussianPosteriorMean P v x = a * x + b) ↔
      0 ≤ a ∧ a < 1 ∧ P = gaussianReal (b / (1 - a)) ((v : ℝ) * a / (1 - a)).toNNReal := by
  let m := b / (1 - a); let A := ((v : ℝ) * a / (1 - a)).toNNReal
  have law (ha : 0 ≤ a) (h₁ : a < 1) : mean (gaussianReal m A) v = fun x ↦ a * x + b := by
    funext x; rw [gaussian_mean]
    have hv := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (NeZero.ne v))
    have hpos : 0 < 1 - a := by linarith
    have hA : (A : ℝ) = (v : ℝ) * a / (1 - a) := Real.coe_toNNReal _ (by positivity)
    have fact : (A : ℝ) / ((A : ℝ) + v) = a := by
      apply (div_eq_iff (by positivity)).2; rw [hA]; field_simp; ring
    rw [fact]; dsimp [m]; field_simp; ring
  constructor
  · intro h
    have e := AnalyticOnNhd.eq_of_frequently_eq (fun x _ ↦ analyticAt_posteriorMean x)
      (fun x _ ↦ (show AnalyticAt ℝ (fun u : ℝ ↦ a * u + b) x by fun_prop)) h
    obtain ⟨ha, h₁⟩ := affine_slope e
    refine ⟨ha, h₁, ?_⟩
    apply (prior_eq_iff_posteriorMean_derivatives_eq _ _ v y).2
    intro n; exact congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv n f y) (e.trans (law ha h₁).symm)
  · rintro ⟨ha, h₁, rfl⟩; exact .of_forall (congrFun (law ha h₁))

end ProbabilityTheory.GaussianDenoising
