/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Density.CDF

/-!
# Importance sampling: the self-normalised estimator and the optimal instrumental density

Let `ν` be a measure on `α`, let `f` be a density with respect to `ν` and `h` a function whose
integral `∫ h f dν` is to be estimated, and let `X₁, X₂, …` be independent with the law of density
`g` (the instrumental density). This file proves the almost sure convergence to `∫ h f dν` of the
importance sampling estimator `(1 / n) ∑ (f / g)(Xᵢ) h(Xᵢ)` and of the self-normalised estimator
`∑ wᵢ h(Xᵢ) / ∑ wᵢ`, with `wᵢ = (f / g)(Xᵢ)`, both by the strong law of large numbers, and the
optimality of the instrumental density `g* = |h f| / ∫ |h f|`: among the probability densities
`g` that are positive almost everywhere where `h f ≠ 0` and for which one term of the estimator has
finite variance, `g*` gives the estimator the least variance, for every sample size.

The chain behind optimality: the variance of one term is `∫ (h f)² / g - (∫ h f)²`
(`variance_importanceSampling`), the estimator has variance `Var_g[(f / g) h] / n`
(`variance_importanceSampling_estimator`), and `g*` minimises `∫ (h f)² / g` by the
Cauchy-Schwarz inequality (`sq_integral_le_integral_sq_div`).

Densities are real valued; the law with density `g` is `ν.withDensity (ENNReal.ofReal ∘ g)`.

## Main definitions

* `admissibleDensities ν f h`: the instrumental densities for which one estimator term has finite
  variance.
* `optimalDensity ν f h = |h f| / ∫ |h f| dν`.

## Main results

* `tendsto_importanceSampling`: consistency of the estimator, for real `f` and `h` of any sign.
  `Cslib.MachineLearning.Sampling.tendsto_isEstimate` in `CSLibExt` states the consistency of the
  estimator with a weight valued in `[0, ∞]`.
* `tendsto_importanceSampling_normalized`: consistency of the self-normalised estimator.
* `variance_importanceSampling_estimator`: the variance of the estimator.
* `isMinOn_variance_optimalDensity`, `variance_estimator_optimal_le`: optimality of `g*`.

## References

* R. Y. Rubinstein and D. P. Kroese, *Simulation and the Monte Carlo Method*, 3rd ed., Wiley,
  2016, chapter 5 (importance sampling and the zero-variance density).
* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités V, "Echantillonnage d'importance" and
  "Densité optimale", <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles
  are licensed under CC BY-NC-SA 4.0.

The file is adapted from the archived `Atlas/CDISProbability/Code/ChapterV/ImportanceSampling.lean`
at revision `58bec24aac8a`, stated there for densities on `ℝ` with respect to Lebesgue measure (see
`docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace MathlibExt.Probability.ImportanceSampling

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

section Density

variable {g : α → ℝ}

/-- Integrals against the law with density `g`. -/
private lemma integral_withDensity_ofReal (hgm : Measurable g) (hg : 0 ≤ g) (φ : α → ℝ) :
    ∫ x, φ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, g x * φ x ∂ν := by
  rw [show (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ ((g x).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hgm.real_toNNReal]
  congr 1
  ext x
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hg x)]

private lemma integrable_withDensity_ofReal_iff (hgm : Measurable g) (hg : 0 ≤ g) (φ : α → ℝ) :
    Integrable φ (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) ↔
      Integrable (fun x ↦ g x * φ x) ν := by
  rw [show (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ ((g x).toNNReal : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul hgm.real_toNNReal]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hg x)]

end Density

section Optimal

variable {a g : α → ℝ}

/-- **Cauchy-Schwarz inequality with a probability density.** Let $\nu$ be a measure on $\alpha$,
let $a, g : \alpha \to \mathbb{R}$ be nonnegative and measurable, with $g$ integrable and
$\int g \, d\nu = 1$, such that $g > 0$ $\nu$-almost everywhere where $a > 0$, and such that
$a^2 / g$ is integrable. Then $\left(\int a \, d\nu\right)^2 \le \int a^2 / g \, d\nu$. -/
theorem sq_integral_le_integral_sq_div (ha : 0 ≤ a) (hg : 0 ≤ g) (ham : Measurable a)
    (hgm : Measurable g) (hgi : Integrable g ν) (hg1 : ∫ x, g x ∂ν = 1)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → a x = 0) (hint : Integrable (fun x ↦ a x ^ 2 / g x) ν) :
    (∫ x, a x ∂ν) ^ 2 ≤ ∫ x, a x ^ 2 / g x ∂ν := by
  set F : α → ℝ := fun x ↦ a x / √(g x)
  set G : α → ℝ := fun x ↦ √(g x)
  have hFG : ∀ᵐ x ∂ν, F x * G x = a x := by
    filter_upwards [hsupp] with x hx
    by_cases hgx : g x = 0
    · simp [F, G, hgx, hx hgx]
    · have : √(g x) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hg x) (Ne.symm hgx))
      simp only [F, G]
      field_simp
  have hF2 : ∀ x, F x ^ 2 = a x ^ 2 / g x := by
    intro x
    simp only [F, div_pow, Real.sq_sqrt (hg x)]
  have hG2 : ∀ x, G x ^ 2 = g x := fun x ↦ Real.sq_sqrt (hg x)
  have hFm : Measurable F := ham.div hgm.sqrt
  have hGm : Measurable G := hgm.sqrt
  have hFL : MemLp F (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal 2 = 2 by simp, memLp_two_iff_integrable_sq hFm.aestronglyMeasurable]
    simpa [hF2] using hint
  have hGL : MemLp G (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal 2 = 2 by simp, memLp_two_iff_integrable_sq hGm.aestronglyMeasurable]
    simpa [hG2] using hgi
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (Eventually.of_forall fun x ↦ div_nonneg (ha x) (Real.sqrt_nonneg _))
    (Eventually.of_forall fun x ↦ Real.sqrt_nonneg _) hFL hGL
  have e1 : ∫ x, F x * G x ∂ν = ∫ x, a x ∂ν := integral_congr_ae hFG
  have e2 : ∫ x, F x ^ (2 : ℝ) ∂ν = ∫ x, a x ^ 2 / g x ∂ν := by
    congr 1; ext x; rw [Real.rpow_two, hF2]
  have e3 : ∫ x, G x ^ (2 : ℝ) ∂ν = 1 := by
    rw [← hg1]; congr 1; ext x; rw [Real.rpow_two, hG2]
  rw [e1, e2, e3, Real.one_rpow, mul_one] at hCS
  have hV : 0 ≤ ∫ x, a x ^ 2 / g x ∂ν :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hg x)
  have hA : 0 ≤ ∫ x, a x ∂ν := integral_nonneg ha
  calc (∫ x, a x ∂ν) ^ 2 ≤ ((∫ x, a x ^ 2 / g x ∂ν) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = ∫ x, a x ^ 2 / g x ∂ν := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hV]

/-- Under the density `a / ∫ a`, the integrand `a² / (a / ∫ a)` is `(∫ a) a`. -/
private lemma sq_div_optimal_eq (x : α) :
    a x ^ 2 / (a x / ∫ y, a y ∂ν) = (∫ y, a y ∂ν) * a x := by
  by_cases hax : a x = 0
  · simp [hax]
  · by_cases hc : ∫ y, a y ∂ν = 0
    · simp [hc]
    · field_simp

/-- The density `a / ∫ a` attains the bound: `∫ a² / (a / ∫ a) = (∫ a)²`. -/
private lemma integral_sq_div_optimal :
    ∫ x, a x ^ 2 / (a x / ∫ y, a y ∂ν) ∂ν = (∫ x, a x ∂ν) ^ 2 := by
  simp_rw [sq_div_optimal_eq, integral_const_mul, sq]

/-- Among the densities `g` positive where `a` is and with `a² / g` integrable, `a / ∫ a`
minimises `∫ a² / g`. -/
private lemma isMinOn_optimal_density (ha : 0 ≤ a) (ham : Measurable a) (hai : Integrable a ν)
    (hpos : 0 < ∫ x, a x ∂ν) :
    let D := {g : α → ℝ | 0 ≤ g ∧ Measurable g ∧ Integrable g ν ∧ ∫ x, g x ∂ν = 1 ∧
      (∀ᵐ x ∂ν, g x = 0 → a x = 0) ∧ Integrable (fun x ↦ a x ^ 2 / g x) ν}
    (fun x ↦ a x / ∫ y, a y ∂ν) ∈ D ∧ IsMinOn (fun g ↦ ∫ x, a x ^ 2 / g x ∂ν) D
      (fun x ↦ a x / ∫ y, a y ∂ν) := by
  intro D
  refine ⟨⟨fun x ↦ div_nonneg (ha x) hpos.le, ham.div_const _, hai.div_const _, ?_, ?_, ?_⟩, ?_⟩
  · rw [integral_div, div_self hpos.ne']
  · refine Eventually.of_forall fun x hx ↦ ?_
    rcases (div_eq_zero_iff.1 hx) with h | h
    · exact h
    · exact absurd h hpos.ne'
  · simp_rw [sq_div_optimal_eq]
    exact hai.const_mul _
  · rintro g ⟨hg, hgm, hgi, hg1, hsupp, hint⟩
    simp only [mem_ofPred_eq, integral_sq_div_optimal]
    exact sq_integral_le_integral_sq_div ha hg ham hgm hgi hg1 hsupp hint

end Optimal

section Estimator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g h : α → ℝ}

omit [MeasurableSpace α] in
private lemma mul_ratio_eq {x : α} (hx : g x = 0 → h x * f x = 0) :
    g x * (f x / g x * h x) = h x * f x := by
  by_cases hgx : g x = 0
  · simp [hgx, hx hgx]
  · field_simp

/-- **Consistency of the importance sampling estimator.** Let $\nu$ be a measure on $\alpha$ and
let $f, g, h : \alpha \to \mathbb{R}$ be measurable, with $g \ge 0$, $h f$ integrable, and $g > 0$
$\nu$-almost everywhere where $h f \ne 0$. Let $X_0, X_1, \ldots : \Omega \to \alpha$ be independent
random variables on a probability space, each with the law of density $g$ with respect to $\nu$.
Then the estimator $\frac{1}{n} \sum_{i < n} \frac{f(X_i)}{g(X_i)} h(X_i)$ converges almost surely
to $\int h f \, d\nu$ as $n \to \infty$. Neither $f$ nor $h$ needs to be nonnegative; when $f$ is a
probability density, the limit is the expectation of $h$ under the law of density $f$. -/
theorem tendsto_importanceSampling (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h) (hg : 0 ≤ g) (hsupp : ∀ᵐ x ∂ν, g x = 0 → h x * f x = 0)
    (hint : Integrable (fun x ↦ h x * f x) ν) {X : ℕ → Ω → α}
    (hlaw : ∀ i, HasLaw (X i) (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (X i ω) / g (X i ω) * h (X i ω)) / n)
      atTop (𝓝 (∫ x, h x * f x ∂ν)) := by
  set φ : α → ℝ := fun x ↦ f x / g x * h x
  have hφ : Measurable φ := (hfm.div hgm).mul hhm
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hY : iIndepFun (fun i ↦ φ ∘ X i) P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hmap : Integrable φ (P.map (X 0)) := by
    rw [(hlaw 0).map_eq, integrable_withDensity_ofReal_iff hgm hg]
    exact hint.congr (hsupp.mono fun x hx ↦ (mul_ratio_eq hx).symm)
  have hint0 : Integrable (φ ∘ X 0) P :=
    (integrable_map_measure hφ.aestronglyMeasurable (hlaw 0).aemeasurable).1 hmap
  have hmean : ∫ ω, (φ ∘ X 0) ω ∂P = ∫ x, h x * f x ∂ν := by
    rw [show ∫ ω, (φ ∘ X 0) ω ∂P = ∫ x, φ x ∂(P.map (X 0)) from
      (integral_map (hlaw 0).aemeasurable hφ.aestronglyMeasurable).symm, (hlaw 0).map_eq,
      integral_withDensity_ofReal hgm hg]
    exact integral_congr_ae (hsupp.mono fun x hx ↦ mul_ratio_eq hx)
  have := strong_law_ae_real (fun i ↦ φ ∘ X i) hint0
    (fun i j hij ↦ hY.indepFun hij) (fun i ↦ (hident i).comp hφ)
  rw [← hmean]
  exact this

/-- **Consistency of the self-normalised importance sampling estimator.** Let $\nu$ be a measure
on $\alpha$ and let $f, g, h : \alpha \to \mathbb{R}$ be measurable, with $g \ge 0$, $f$ integrable
with $\int f \, d\nu = 1$, $h f$ integrable, and $g > 0$ $\nu$-almost everywhere where $f \ne 0$.
Let $X_0, X_1, \ldots : \Omega \to \alpha$ be independent random variables on a probability space,
each with the law of density $g$ with respect to $\nu$. Then, with the weights
$w_i = f(X_i) / g(X_i)$, the estimator $\sum_{i < n} w_i h(X_i) / \sum_{i < n} w_i$ converges almost
surely to $\int h f \, d\nu$ as $n \to \infty$. -/
theorem tendsto_importanceSampling_normalized (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h) (hg : 0 ≤ g) (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hint : Integrable (fun x ↦ h x * f x) ν) (hfi : Integrable f ν) (hf1 : ∫ x, f x ∂ν = 1)
    {X : ℕ → Ω → α} (hlaw : ∀ i, HasLaw (X i) (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (X i ω) / g (X i ω) * h (X i ω)) /
      ∑ i ∈ Finset.range n, f (X i ω) / g (X i ω)) atTop (𝓝 (∫ x, h x * f x ∂ν)) := by
  have hA := tendsto_importanceSampling hfm hgm hhm hg
    (hsupp.mono fun x hx hgx ↦ by simp [hx hgx]) hint hlaw hindep
  have hB := tendsto_importanceSampling (h := fun _ ↦ 1) hfm hgm measurable_const hg
    (hsupp.mono fun x hx hgx ↦ by simp [hx hgx]) (by simpa using hfi) hlaw hindep
  filter_upwards [hA, hB] with ω hAω hBω
  simp only [one_mul, mul_one, hf1] at hBω
  have := hAω.div hBω one_ne_zero
  rw [div_one] at this
  refine this.congr fun n ↦ ?_
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · simp [Nat.cast_eq_zero.1 hn]
  · exact div_div_div_cancel_right₀ hn _ _

/-- **Variance of one importance sampling term.** Let $\nu$ be a measure on $\alpha$ and let
$f, g, h : \alpha \to \mathbb{R}$, with $g$ measurable, nonnegative and integrable with
$\int g \, d\nu = 1$, and $g > 0$ $\nu$-almost everywhere where $h f \ne 0$. If $(f / g) h$ is
square integrable for the law with density $g$, then its variance under that law is
$\int (h f)^2 / g \, d\nu - \left(\int h f \, d\nu\right)^2$. -/
theorem variance_importanceSampling (hgm : Measurable g) (hg : 0 ≤ g) (hgi : Integrable g ν)
    (hg1 : ∫ x, g x ∂ν = 1) (hsupp : ∀ᵐ x ∂ν, g x = 0 → h x * f x = 0)
    (hL2 : MemLp (fun x ↦ f x / g x * h x) 2 (ν.withDensity fun x ↦ ENNReal.ofReal (g x))) :
    Var[fun x ↦ f x / g x * h x; ν.withDensity fun x ↦ ENNReal.ofReal (g x)] =
      (∫ x, (h x * f x) ^ 2 / g x ∂ν) - (∫ x, h x * f x ∂ν) ^ 2 := by
  have := isProbabilityMeasure_withDensity_ofReal hg hgi hg1
  rw [variance_eq_sub hL2]
  simp only [Pi.pow_apply, integral_withDensity_ofReal hgm hg]
  rw [integral_congr_ae (hsupp.mono fun x hx ↦ mul_ratio_eq hx)]
  congr 2
  ext x
  by_cases hgx : g x = 0
  · simp [hgx]
  · field_simp

/-- **Finite variance of one importance sampling term.** Let $\nu$ be a measure on $\alpha$ and
let $f, g, h : \alpha \to \mathbb{R}$ be measurable, with $g \ge 0$. Then $(f / g) h$ is square
integrable for the law with density $g$ if and only if $(h f)^2 / g$ is integrable with respect to
$\nu$. -/
theorem memLp_two_ratio_iff (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hg : 0 ≤ g) :
    MemLp (fun x ↦ f x / g x * h x) 2 (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) ↔
      Integrable (fun x ↦ (h x * f x) ^ 2 / g x) ν := by
  have hm : AEStronglyMeasurable (fun x ↦ f x / g x * h x)
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
    ((hfm.div hgm).mul hhm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, integrable_withDensity_ofReal_iff hgm hg]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hgx : g x = 0
  · simp [hgx]
  · simp only
    field_simp

/-- **Variance of the importance sampling estimator.** Let $\nu$ be a measure on $\alpha$ and let
$f, g, h : \alpha \to \mathbb{R}$ be measurable, with $(f / g) h$ square integrable for the law
with density $g$ with respect to $\nu$. Let $X_0, X_1, \ldots : \Omega \to \alpha$ be independent
random variables, each with the law of density $g$. Then for every $n$ the estimator
$\frac{1}{n} \sum_{i < n} (f / g)(X_i) \, h(X_i)$ has variance
$\operatorname{Var}_g[(f / g) h] / n$ (both sides are $0$ when $n = 0$). -/
theorem variance_importanceSampling_estimator (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h)
    (hL2 : MemLp (fun x ↦ f x / g x * h x) 2 (ν.withDensity fun x ↦ ENNReal.ofReal (g x)))
    {X : ℕ → Ω → α} (hlaw : ∀ i, HasLaw (X i) (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hindep : iIndepFun X P) (n : ℕ) :
    Var[fun ω ↦ (∑ i ∈ Finset.range n, f (X i ω) / g (X i ω) * h (X i ω)) / n; P] =
      Var[fun x ↦ f x / g x * h x; ν.withDensity fun x ↦ ENNReal.ofReal (g x)] / n := by
  set φ : α → ℝ := fun x ↦ f x / g x * h x
  have hφ : Measurable φ := (hfm.div hgm).mul hhm
  have hterm : ∀ i, Var[φ ∘ X i; P] = Var[φ; ν.withDensity fun x ↦ ENNReal.ofReal (g x)] :=
    fun i ↦ by rw [← (hlaw i).map_eq, variance_map hφ.aemeasurable (hlaw i).aemeasurable]
  have hL2' : ∀ i, MemLp (φ ∘ X i) 2 P := fun i ↦ by
    rw [← (hlaw i).map_eq] at hL2
    exact hL2.comp_of_map (hlaw i).aemeasurable
  have hsum : Var[fun ω ↦ ∑ i ∈ Finset.range n, φ (X i ω); P] =
      n * Var[φ; ν.withDensity fun x ↦ ENNReal.ofReal (g x)] := by
    have := IndepFun.variance_sum (s := Finset.range n) (fun i _ ↦ hL2' i)
      (fun i _ j _ hij ↦ (hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)).indepFun hij)
    rw [show (fun ω ↦ ∑ i ∈ Finset.range n, φ (X i ω)) = ∑ i ∈ Finset.range n, φ ∘ X i by
      ext ω; simp, this]
    simp [hterm]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, div_zero]
    exact variance_zero P
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [show (fun ω ↦ (∑ i ∈ Finset.range n, φ (X i ω)) / n) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (X i ω) by ext ω; rw [div_eq_inv_mul],
    variance_const_mul, hsum]
  field_simp

end Estimator

section OptimalVariance

variable {f h : α → ℝ}

/-- **Admissible instrumental densities.** For a measure $\nu$ on $\alpha$ and
$f, h : \alpha \to \mathbb{R}$, the set of measurable, nonnegative, integrable functions $g$ with
$\int g \, d\nu = 1$ (probability densities with respect to $\nu$) such that $g > 0$
$\nu$-almost everywhere where $h f \ne 0$ and $(h f)^2 / g$ is integrable, that is, such that one
importance sampling term has finite variance (`memLp_two_ratio_iff`). -/
def admissibleDensities (ν : Measure α) (f h : α → ℝ) : Set (α → ℝ) :=
  {g | 0 ≤ g ∧ Measurable g ∧ Integrable g ν ∧ ∫ x, g x ∂ν = 1 ∧
    (∀ᵐ x ∂ν, g x = 0 → h x * f x = 0) ∧ Integrable (fun x ↦ (h x * f x) ^ 2 / g x) ν}

/-- **The optimal instrumental density** $g^* = |h f| / \int |h f| \, d\nu$. It is a probability
density when $0 < \int |h f| \, d\nu < \infty$; otherwise it is the zero function, by the
conventions $a / 0 = 0$ and $\int |h f| = 0$ for a non-integrable integrand. -/
noncomputable def optimalDensity (ν : Measure α) (f h : α → ℝ) : α → ℝ :=
  fun x ↦ |h x * f x| / ∫ y, |h y * f y| ∂ν

/-- The variance of one term under an admissible `g` is `∫ (h f)² / g - (∫ h f)²`. -/
private lemma variance_eq_of_mem_admissibleDensities (hfm : Measurable f) (hhm : Measurable h)
    {g : α → ℝ} (hgD : g ∈ admissibleDensities ν f h) :
    Var[fun x ↦ f x / g x * h x; ν.withDensity fun x ↦ ENNReal.ofReal (g x)] =
      (∫ x, (h x * f x) ^ 2 / g x ∂ν) - (∫ x, h x * f x ∂ν) ^ 2 := by
  obtain ⟨hg, hgm, hgi, hg1, hsupp, hint⟩ := hgD
  exact variance_importanceSampling hgm hg hgi hg1 hsupp
    ((memLp_two_ratio_iff hfm hgm hhm hg).2 hint)

/-- **The optimal instrumental density minimises the variance of one term.** Let $\nu$ be a
measure on $\alpha$ and let $f, h : \alpha \to \mathbb{R}$ be measurable, with $h f$ integrable
and $\int |h f| \, d\nu > 0$. Then $g^* = |h f| / \int |h f| \, d\nu$ is an admissible instrumental
density, and among all admissible densities $g$ it minimises the variance of $(f / g) h$ under the
law with density $g$. -/
theorem isMinOn_variance_optimalDensity (hfm : Measurable f) (hhm : Measurable h)
    (hint : Integrable (fun x ↦ h x * f x) ν) (hpos : 0 < ∫ x, |h x * f x| ∂ν) :
    optimalDensity ν f h ∈ admissibleDensities ν f h ∧
      IsMinOn (fun g ↦ Var[fun x ↦ f x / g x * h x;
        ν.withDensity fun x ↦ ENNReal.ofReal (g x)]) (admissibleDensities ν f h)
        (optimalDensity ν f h) := by
  have ha : Measurable fun x ↦ |h x * f x| := by fun_prop
  obtain ⟨hmem, hmin⟩ :=
    isMinOn_optimal_density (fun x ↦ abs_nonneg (h x * f x)) ha hint.abs hpos
  have hD : {g : α → ℝ | 0 ≤ g ∧ Measurable g ∧ Integrable g ν ∧ ∫ x, g x ∂ν = 1 ∧
      (∀ᵐ x ∂ν, g x = 0 → |h x * f x| = 0) ∧ Integrable (fun x ↦ |h x * f x| ^ 2 / g x) ν} =
      admissibleDensities ν f h := by
    ext g
    simp only [admissibleDensities, abs_eq_zero, sq_abs]
  rw [hD] at hmem hmin
  have hmem' : optimalDensity ν f h ∈ admissibleDensities ν f h := hmem
  refine ⟨hmem', isMinOn_iff.2 fun g hg ↦ ?_⟩
  have hle : ∫ x, (h x * f x) ^ 2 / optimalDensity ν f h x ∂ν ≤
      ∫ x, (h x * f x) ^ 2 / g x ∂ν := by
    have := isMinOn_iff.1 hmin g hg
    simp only [sq_abs] at this
    exact this
  rw [variance_eq_of_mem_admissibleDensities hfm hhm hg,
    variance_eq_of_mem_admissibleDensities hfm hhm hmem']
  linarith

/-- **Optimality of $g^*$ for every sample size.** Let $\nu$ be a measure on $\alpha$ and let
$f, h : \alpha \to \mathbb{R}$ be measurable, with $h f$ integrable and
$\int |h f| \, d\nu > 0$, and let $g$ be an admissible instrumental density
(`admissibleDensities`). Let $X_0, X_1, \ldots$ be independent random variables on a measure space
$(\Omega, P)$, each with the law of density $g$ with respect to $\nu$, and $Y_0, Y_1, \ldots$
independent random variables on $(\Omega', P')$, each with the law of density
$g^* = |h f| / \int |h f| \, d\nu$. Then for every $n$, the importance sampling estimator built on
$Y_0, \ldots, Y_{n-1}$ with $g^*$ has a variance no larger than the one built on
$X_0, \ldots, X_{n-1}$ with $g$. -/
theorem variance_estimator_optimal_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (hfm : Measurable f) (hhm : Measurable h) (hint : Integrable (fun x ↦ h x * f x) ν)
    (hpos : 0 < ∫ x, |h x * f x| ∂ν) {g : α → ℝ} (hgD : g ∈ admissibleDensities ν f h)
    {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hXi : iIndepFun X P) {Y : ℕ → Ω' → α}
    (hY : ∀ i, HasLaw (Y i)
      (ν.withDensity fun x ↦ ENNReal.ofReal (optimalDensity ν f h x)) P')
    (hYi : iIndepFun Y P') (n : ℕ) :
    Var[fun ω ↦ (∑ i ∈ Finset.range n,
        f (Y i ω) / optimalDensity ν f h (Y i ω) * h (Y i ω)) / n; P'] ≤
      Var[fun ω ↦ (∑ i ∈ Finset.range n, f (X i ω) / g (X i ω) * h (X i ω)) / n; P] := by
  obtain ⟨hmem, hmin⟩ := isMinOn_variance_optimalDensity hfm hhm hint hpos
  have hL2 : ∀ {k : α → ℝ}, k ∈ admissibleDensities ν f h →
      MemLp (fun x ↦ f x / k x * h x) 2 (ν.withDensity fun x ↦ ENNReal.ofReal (k x)) :=
    fun hk ↦ (memLp_two_ratio_iff hfm hk.2.1 hhm hk.1).2 hk.2.2.2.2.2
  rw [variance_importanceSampling_estimator hfm hmem.2.1 hhm (hL2 hmem) hY hYi,
    variance_importanceSampling_estimator hfm hgD.2.1 hhm (hL2 hgD) hX hXi]
  exact div_le_div_of_nonneg_right (hmin hgD) (Nat.cast_nonneg n)

end OptimalVariance

end MathlibExt.Probability.ImportanceSampling
