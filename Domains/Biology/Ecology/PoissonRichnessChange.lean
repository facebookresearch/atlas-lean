/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Change in expected species richness under Poisson counts

A survey region holds `k` possible species. At each time `t` of an open set `I` of times, the
species counts have Poisson laws of means `λᵢ(t) = A(t) pᵢ(t)`, where `A(t) > 0` is the expected
total abundance and `pᵢ(t) > 0` are the species proportions. The expected richness `R(t)`, the
expected number of species with a positive count, is `∑ i, (1 - exp (-λᵢ(t)))`, and its derivative
splits into an abundance term and a composition term, both weighted by the probabilities
`wᵢ(t) = λᵢ(t) exp (-λᵢ(t))` that species `i` has exactly one individual:
`R'(t) = (∑ i, wᵢ(t)) A'(t) / A(t) + ∑ i, wᵢ(t) pᵢ'(t) / pᵢ(t)`.

## Main results

* `integral_card_pos_eq_sum_one_sub_exp`: for a joint law of the counts whose marginals are
  Poisson, the expected number of species with a positive count is `∑ i, (1 - exp (-λᵢ))`.
* `hasDerivAt_integral_card_pos`: the derivative of the expected richness, its two terms and the
  singleton probabilities, for joint laws with Poisson marginals and any dependence between the
  counts.
* `hasDerivAt_integral_card_pos_pi`: the same for independent Poisson counts and proportions
  summing to one, the model of the source.

## Implementation notes

The counts are real-valued: the joint law of the counts at time `t` is a measure `μ t` on
`Fin k → ℝ`, and the law of each count is `poissonProbMeasure`, the Poisson law on `ℝ`. A
species is present when its count is positive, so the richness of `x : Fin k → ℝ` is
`#{i | 0 < x i}` and the expected richness is its integral against `μ t`. The means enter as
`(A t * p i t).toNNReal`, which is `A t * p i t` on `I`, where `A` and the `p i` are positive.
Only the laws at times in `I` are constrained, and nothing links the laws at different times. The
derivative is that of `∑ i, (1 - exp (-λᵢ(t)))`, which equals the expected richness on the open
set `I`, written with `λᵢ' = A' pᵢ + A pᵢ'`; the singleton probabilities are the point
probabilities at `1` (`poissonProbMeasure_real_singleton`). Independence, `1 ≤ k` and
`∑ i, p i t = 1` are not needed: `hasDerivAt_integral_card_pos` does without them, and
`hasDerivAt_integral_card_pos_pi` keeps the last two as `_hk` and `_hsum`.

## References

* [H. Shimadzu, *On species richness and rarefaction: size- and coverage-based techniques
  quantify different characteristics of richness change in biodiversity*][shimadzu2018richness]:
  richness (Section 2, Definition 1 and equation (1)), independent Poisson counts (Section 3.1),
  expected richness as `k` minus the expected number of absent species (Section 3.4, equation
  (9)), and the decomposition of its derivative, stated there as an approximation for a pooled
  sample of a fixed large size (Section 5, Lemma 1, Theorem 1 and equation (15)).
-/

@[expose] public section

open MeasureTheory Real Set
open scoped NNReal Finset

namespace Domains.Biology.Ecology.PoissonRichnessChange

open MathlibExt.Probability.PoissonWeakConvergence

-- A count with the Poisson law of mean `λ` on `ℝ` is positive with probability `1 - e^{-λ}`:
-- the law puts no mass below `0`, and its point probability at `0` is `e^{-λ}`.
private theorem poissonProbMeasure_real_Ioi_zero (lam : ℝ≥0) :
    (poissonProbMeasure lam : Measure ℝ).real (Ioi 0) = 1 - exp (-(lam : ℝ)) := by
  have hneg : (poissonProbMeasure lam : Measure ℝ).real (Iio 0) = 0 := by
    rw [show ((poissonProbMeasure lam : ProbabilityMeasure ℝ) : Measure ℝ) =
        (ProbabilityTheory.poissonMeasure lam).map (Nat.cast : ℕ → ℝ) from rfl,
      map_measureReal_apply measurable_from_nat measurableSet_Iio]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
      ext n
      simp
    simp [this]
  have hIic : (poissonProbMeasure lam : Measure ℝ).real (Iic 0) = exp (-(lam : ℝ)) := by
    rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton 0), hneg,
      zero_add]
    simpa using poissonProbMeasure_real_singleton lam 0
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hIic]

/-- **Expected number of species present under Poisson counts.**
Let $k$ be a natural number and let $\mu$ be a measure on $\mathbb{R}^k$, read as the joint law
of the counts $x_1, \dots, x_k$ of $k$ species, whose image under each coordinate map
$x \mapsto x_i$ is the Poisson law on $\mathbb{R}$ of mean $\lambda_i \ge 0$, the probability
measure that gives each natural number $r$ the mass $e^{-\lambda_i}\lambda_i^r/r!$. Nothing is
assumed about how the counts depend on one another. Then the integral against $\mu$ of the number
of species with a positive count is

$$\int \#\{i : x_i > 0\}\,d\mu(x) = \sum_{i=1}^k \bigl(1 - e^{-\lambda_i}\bigr).$$

Source: derived here; [H. Shimadzu, *On species richness and rarefaction: size- and
coverage-based techniques quantify different characteristics of richness change in biodiversity*
(Section 2, Definition 1 and equation (1); Section 3.4, equation (9))][shimadzu2018richness]
defines richness as the number of species with a positive count and writes its expectation as $k$
minus the expected number of absent species. -/
theorem integral_card_pos_eq_sum_one_sub_exp {k : ℕ} (μ : Measure (Fin k → ℝ))
    (lam : Fin k → ℝ≥0)
    (hμ : ∀ i, μ.map (fun x => x i) = (poissonProbMeasure (lam i) : Measure ℝ)) :
    ∫ x, (#{i | 0 < x i} : ℝ) ∂μ = ∑ i, (1 - exp (-(lam i : ℝ))) := by
  have hcard : ∀ x : Fin k → ℝ,
      (#{i | 0 < x i} : ℝ) = ∑ i, (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i) := by
    intro x
    rw [Finset.natCast_card_filter]
    simp [Set.indicator_apply]
  simp_rw [hcard]
  have hm : ∀ i, AEMeasurable (fun x : Fin k → ℝ => x i) μ := fun i =>
    (measurable_pi_apply i).aemeasurable
  have hg : Measurable ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ioi
  have hint : ∀ i, Integrable (fun x : Fin k → ℝ => (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i))
      μ := by
    intro i
    refine (integrable_map_measure hg.aestronglyMeasurable (hm i)).1 ?_
    rw [hμ i]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_map (hm i) hg.aestronglyMeasurable, hμ i,
    integral_indicator_one measurableSet_Ioi]
  exact poissonProbMeasure_real_Ioi_zero (lam i)

/-- **Change in expected Poisson richness for counts with Poisson marginals.**
Let $I$ be an open set of real times, such as an open interval, and $k$ a natural number. Let $A$
and $p_1, \dots, p_k$ be real functions, differentiable on $I$, with $A(t) > 0$ and $p_i(t) > 0$
for $t \in I$, and put $\lambda_i(t) = A(t)\,p_i(t)$. For each real $t$ let $\mu_t$ be a measure
on $\mathbb{R}^k$, read as the joint law of the counts of $k$ species at time $t$, such that for
$t \in I$ its image under each coordinate map $x \mapsto x_i$ is the Poisson law on $\mathbb{R}$
of mean $\lambda_i(t)$, the probability measure that gives each natural number $r$ the mass
$e^{-\lambda_i(t)}\lambda_i(t)^r/r!$. Nothing is assumed about how the counts depend on one
another, and nothing links the laws at different times. Let
$R(t) = \int \#\{i : x_i > 0\}\,d\mu_t(x)$ and $w_i(t) = \lambda_i(t)\,e^{-\lambda_i(t)}$. Then
at each $t \in I$, $\mu_t(\{x : x_i = 1\}) = w_i(t)$ for every $i$, and $R$ is differentiable at
$t$ with

$$R'(t) = \Bigl(\sum_{i=1}^k w_i(t)\Bigr)\frac{A'(t)}{A(t)}
  + \sum_{i=1}^k w_i(t)\,\frac{p_i'(t)}{p_i(t)}.$$

Source: derived here, following [H. Shimadzu, *On species richness and rarefaction: size- and
coverage-based techniques quantify different characteristics of richness change in biodiversity*
(Section 5, Lemma 1, Theorem 1 and equation (15))][shimadzu2018richness], which states the
decomposition as an approximation, through the Poisson limit, for the expected number of species
in a pooled sample of a fixed large size. -/
theorem hasDerivAt_integral_card_pos {k : ℕ} {I : Set ℝ} (hI : IsOpen I) {A : ℝ → ℝ}
    {p : Fin k → ℝ → ℝ} (hA : DifferentiableOn ℝ A I) (hp : ∀ i, DifferentiableOn ℝ (p i) I)
    (hA0 : ∀ t ∈ I, 0 < A t) (hp0 : ∀ i, ∀ t ∈ I, 0 < p i t) (μ : ℝ → Measure (Fin k → ℝ))
    (hμ : ∀ t ∈ I, ∀ i, (μ t).map (fun x => x i) =
      (poissonProbMeasure (A t * p i t).toNNReal : Measure ℝ))
    {t : ℝ} (ht : t ∈ I) :
    (∀ i, (μ t).real {x | x i = 1} = A t * p i t * exp (-(A t * p i t))) ∧
      HasDerivAt (fun s => ∫ x, (#{i | 0 < x i} : ℝ) ∂μ s)
        ((∑ i, A t * p i t * exp (-(A t * p i t))) * (deriv A t / A t) +
          ∑ i, A t * p i t * exp (-(A t * p i t)) * (deriv (p i) t / p i t)) t := by
  have hlam : ∀ s ∈ I, ∀ i, ((A s * p i s).toNNReal : ℝ) = A s * p i s := fun s hs i =>
    Real.coe_toNNReal _ (mul_pos (hA0 s hs) (hp0 i s hs)).le
  refine ⟨fun i => ?_, ?_⟩
  · rw [show {x : Fin k → ℝ | x i = 1} = (fun x : Fin k → ℝ => x i) ⁻¹' {1} from rfl,
      ← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton 1), hμ t ht i]
    have h1 := poissonProbMeasure_real_singleton (A t * p i t).toNNReal 1
    rw [Nat.cast_one] at h1
    rw [h1, hlam t ht i]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    ring
  · have hev : (fun s => ∫ x, (#{i | 0 < x i} : ℝ) ∂μ s) =ᶠ[nhds t]
        fun s => ∑ i, (1 - exp (-(A s * p i s))) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [integral_card_pos_eq_sum_one_sub_exp (μ s) _ (hμ s hs)]
      exact Finset.sum_congr rfl fun i _ => by rw [hlam s hs i]
    have hderiv : HasDerivAt (fun s => ∑ i, (1 - exp (-(A s * p i s))))
        (∑ i, exp (-(A t * p i t)) * (deriv A t * p i t + A t * deriv (p i) t)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have h1 := (hA.differentiableAt (hI.mem_nhds ht)).hasDerivAt
      have h2 := ((hp i).differentiableAt (hI.mem_nhds ht)).hasDerivAt
      convert ((h1.mul h2).neg.exp).const_sub 1 using 1
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring
    refine (hderiv.congr_of_eventuallyEq hev).congr_deriv ?_
    have hA' := (hA0 t ht).ne'
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp' := (hp0 i t ht).ne'
    field_simp

/-- **Change in expected Poisson richness: abundance and composition terms.**
Let $k \ge 1$ species be surveyed over an open set $I$ of real times, such as an open interval.
Let $A$ and $p_1, \dots, p_k$ be real functions, differentiable on $I$, with $A(t) > 0$,
$p_i(t) > 0$ and $\sum_{i=1}^k p_i(t) = 1$ for $t \in I$, read as the expected total abundance
and the species proportions. Put $\lambda_i(t) = A(t)\,p_i(t)$. For each real $t$ let $\mu_t$ be
a measure on $\mathbb{R}^k$, read as the joint law of the species counts at time $t$, and suppose
that for $t \in I$ it is the product of the Poisson laws on $\mathbb{R}$ of means
$\lambda_1(t), \dots, \lambda_k(t)$, where the Poisson law of mean $\lambda$ gives each natural
number $r$ the probability $e^{-\lambda}\lambda^r/r!$: at each such time the counts are
independent and Poisson, and nothing links the laws at different times. Let
$R(t) = \int \#\{i : x_i > 0\}\,d\mu_t(x)$, which for $t \in I$ is the expected number of
species with a positive count, and let $w_i(t) = \lambda_i(t)\,e^{-\lambda_i(t)}$. Then at each
$t \in I$, $w_i(t) = \mu_t(\{x : x_i = 1\})$ is the probability that species $i$ has count
exactly $1$, and $R$ is differentiable at $t$ with

$$R'(t) = \Bigl(\sum_{i=1}^k w_i(t)\Bigr)\frac{A'(t)}{A(t)}
  + \sum_{i=1}^k w_i(t)\,\frac{p_i'(t)}{p_i(t)}.$$

The identity holds without the hypotheses $k \ge 1$ and $\sum_{i=1}^k p_i(t) = 1$, which are
kept as part of the model.

Source: derived here, following [H. Shimadzu, *On species richness and rarefaction: size- and
coverage-based techniques quantify different characteristics of richness change in biodiversity*
(Section 5, Lemma 1, Theorem 1 and equation (15))][shimadzu2018richness], which states the
decomposition as an approximation, through the Poisson limit, for the expected number of species
in a pooled sample of a fixed large size. -/
theorem hasDerivAt_integral_card_pos_pi {k : ℕ} (_hk : 1 ≤ k) {I : Set ℝ} (hI : IsOpen I)
    {A : ℝ → ℝ} {p : Fin k → ℝ → ℝ} (hA : DifferentiableOn ℝ A I)
    (hp : ∀ i, DifferentiableOn ℝ (p i) I) (hA0 : ∀ t ∈ I, 0 < A t)
    (hp0 : ∀ i, ∀ t ∈ I, 0 < p i t) (_hsum : ∀ t ∈ I, ∑ i, p i t = 1)
    (μ : ℝ → Measure (Fin k → ℝ))
    (hμ : ∀ t ∈ I, μ t = Measure.pi fun i =>
      (poissonProbMeasure (A t * p i t).toNNReal : Measure ℝ))
    {t : ℝ} (ht : t ∈ I) :
    (∀ i, (μ t).real {x | x i = 1} = A t * p i t * exp (-(A t * p i t))) ∧
      HasDerivAt (fun s => ∫ x, (#{i | 0 < x i} : ℝ) ∂μ s)
        ((∑ i, A t * p i t * exp (-(A t * p i t))) * (deriv A t / A t) +
          ∑ i, A t * p i t * exp (-(A t * p i t)) * (deriv (p i) t / p i t)) t :=
  hasDerivAt_integral_card_pos hI hA hp hA0 hp0 μ
    (fun s hs i => by rw [hμ s hs]; exact (measurePreserving_eval _ i).map_eq) ht

end Domains.Biology.Ecology.PoissonRichnessChange
