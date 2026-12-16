/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariate-assisted local false discovery rate for replicability

Replicability analysis asks which features are non-null in both of two primary studies. Each
feature $i$ has p-values $p_{1i}, p_{2i}$ in the two studies and an auxiliary covariate $x_i$, a
p-value from a related study. Hidden states $\theta_{1i}, \theta_{2i}, \zeta_i \in \{0, 1\}$ mark
non-null effects. In the source's model, the joint state $s_i = (\theta_{1i}, \theta_{2i}, \zeta_i)$
has prior weights $\xi_{klr}$ on $S = \{0, 1\}^3$, and given the states the three p-values are
independent, uniform under the null and with densities $f_{11}, f_{21}, f_{31}$ under the
alternative. The replicability null is $s_i \in \mathcal H = S \setminus \{(1, 1, 0), (1, 1, 1)\}$,
and its local false discovery rate is `covariateLfdr`.

## Main definitions

* `covariateLfdr`: the covariate-assisted local false discovery rate
  $\mathrm{Lfdr}(p_1, p_2, x)$, the share of the eight-group mixture density at $(p_1, p_2, x)$
  that comes from the states of $\mathcal H$.

## Main results

* `posterior_eq_covariateLfdr`: for weights $\xi_{klr} \ge 0$ summing to $1$, measurable
  non-null densities positive on $(0, 1)$ and the finite measures $\kappa(s)$ on $(0, 1)^3$ with the
  product densities, $\mathrm{Lfdr}$ is the posterior probability of $\mathcal H$ given the three
  p-values, and $1 - \mathrm{Lfdr}$ that of the replicable states, for $\kappa \circ \pi$-almost
  every observation.
* `covariateLfdr_monotoneOn_p₁` and `covariateLfdr_monotoneOn_p₂`: for non-increasing positive
  alternative densities, $\mathrm{Lfdr}$ is non-decreasing in $p_1$ and in $p_2$.
* `covariateLfdr_monotoneOn_x`: it is non-decreasing in $x$ when, in addition,
  $\xi_{kl1} \xi_{110} \le \xi_{kl0} \xi_{111}$ for every $(k, l) \ne (1, 1)$;
  `covariateLfdr_not_monotone_x` gives weights without this condition for which it decreases.
* `covariateLfdr_eq_fourGroup`: when the weighted covariate term $m(x)$ is nonzero, $\mathrm{Lfdr}$
  is the local false discovery rate of the four-group replicability mixture of $(p_1, p_2)$ whose
  weights $\eta_{kl}(x)$ depend on the covariate.
* `stepUp_threshold`: for $\alpha \ge 0$, the step-up rule on increasing local false discovery
  rates rejects at least as many features as any threshold set with estimated false discovery rate
  at most $\alpha$, and exactly a threshold set when no later rate ties with the last rejected one.

## Implementation notes

* States are triples in `Fin 2 × Fin 2 × Fin 2`, and the weights are a function
  `ξ : Fin 2 → Fin 2 → Fin 2 → ℝ`. The null densities are the constant function `1`, whose value
  on $(0, 1)$ is that of the uniform density, through the helper `stateDensity`.
* In `stepUp_threshold` the features are indexed by `Fin m` from $0$, the rates $\ell$ enter
  `bayesFDRCount` through its argument $1 - \ell$, and $\hat k$ is `bayesFDRCount (1 - ℓ) α`.
* Not stated here: the asymptotic control of the false discovery rate by the step-up rule, the
  estimation of the weights and densities, and the Cauchy combination of several covariates.

## References

* Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
  hypothesis testing with applications to replicability analysis of high-throughput experimental
  data", *BMC Bioinformatics* 26 (2025), 163, Methods, https://doi.org/10.1186/s12859-025-06163-8.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.AssociationTests.CovariateAssistedReplicability

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

-- The density of a p-value in the hidden state `k`: the uniform density `1` for `k = 0` and the
-- non-null density `f` for `k = 1`.
@[nolint docBlame]
noncomputable def stateDensity (f : ℝ → ℝ) (k : Fin 2) (u : ℝ) : ℝ := if k = 1 then f u else 1

/-- **Covariate-assisted local false discovery rate for replicability.** For weights $\xi_{klr}$
indexed by the states $(k, l, r) \in S = \{0, 1\}^3$, functions $f_{11}, f_{21}, f_{31}$ and points
$p_1, p_2, x$, let $f_{10} = f_{20} = f_{30} = 1$ be the constant function $1$, and let
$\mathcal H = S \setminus \{(1, 1, 0), (1, 1, 1)\}$. The covariate-assisted local false discovery
rate is

$$\mathrm{Lfdr}(p_1, p_2, x) = \frac{\sum_{(k, l, r) \in \mathcal H} \xi_{klr}\, f_{1k}(p_1)\,
f_{2l}(p_2)\, f_{3r}(x)}{\sum_{(k, l, r) \in S} \xi_{klr}\, f_{1k}(p_1)\, f_{2l}(p_2)\,
f_{3r}(x)},$$

which is $0$ when the denominator is $0$. In the source's model, $p_1$ and $p_2$ are a feature's
p-values in two primary studies and $x$ is an auxiliary covariate; the state $(k, l, r)$ marks a
non-null effect in study 1, in study 2 and in the auxiliary study, with prior weight $\xi_{klr}$;
given the state, the p-values are independent with densities $f_{1k}$, $f_{2l}$ and $f_{3r}$, the
constant $1$ being the uniform density on $(0, 1)$; and $\mathcal H$ is the replicability null,
the states that are not non-null in both primary studies.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "The oracle procedure", the eight-group model
and Equation (1), which is stated there for weights $\xi_{klr}$ of a prior on $S$ and densities on
$(0, 1)$; here the weights and the non-null densities are any real numbers and real functions. -/
noncomputable def covariateLfdr (ξ : Fin 2 → Fin 2 → Fin 2 → ℝ) (f₁₁ f₂₁ f₃₁ : ℝ → ℝ)
    (p₁ p₂ x : ℝ) : ℝ :=
  (∑ k, ∑ l, ∑ r, if k = 1 ∧ l = 1 then 0 else
      ξ k l r * stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂ * stateDensity f₃₁ r x) /
    ∑ k, ∑ l, ∑ r, ξ k l r * stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂ * stateDensity f₃₁ r x

section Algebra

variable {ξ : Fin 2 → Fin 2 → Fin 2 → ℝ} {f₁₁ f₂₁ f₃₁ : ℝ → ℝ}

@[simp] private theorem stateDensity_zero (f : ℝ → ℝ) (u : ℝ) : stateDensity f 0 u = 1 := by
  simp [stateDensity]

@[simp] private theorem stateDensity_one (f : ℝ → ℝ) (u : ℝ) : stateDensity f 1 u = f u := by
  simp [stateDensity]

-- The local false discovery rate written out over the eight states.
private theorem covariateLfdr_eq (ξ : Fin 2 → Fin 2 → Fin 2 → ℝ) (f₁₁ f₂₁ f₃₁ : ℝ → ℝ)
    (p₁ p₂ x : ℝ) :
    covariateLfdr ξ f₁₁ f₂₁ f₃₁ p₁ p₂ x =
      (ξ 0 0 0 + ξ 0 0 1 * f₃₁ x + ξ 0 1 0 * f₂₁ p₂ + ξ 0 1 1 * f₂₁ p₂ * f₃₁ x +
          ξ 1 0 0 * f₁₁ p₁ + ξ 1 0 1 * f₁₁ p₁ * f₃₁ x) /
        (ξ 0 0 0 + ξ 0 0 1 * f₃₁ x + ξ 0 1 0 * f₂₁ p₂ + ξ 0 1 1 * f₂₁ p₂ * f₃₁ x +
          ξ 1 0 0 * f₁₁ p₁ + ξ 1 0 1 * f₁₁ p₁ * f₃₁ x +
          (ξ 1 1 0 * f₁₁ p₁ * f₂₁ p₂ + ξ 1 1 1 * f₁₁ p₁ * f₂₁ p₂ * f₃₁ x)) := by
  unfold covariateLfdr
  congr 1
  · simp [Fin.sum_univ_two]
    ring
  · simp [Fin.sum_univ_two]
    ring

-- A ratio `(a + b t) / (a + (b + c) t)` does not increase in `t > 0`.
private theorem ratio_antitone {a b c t t' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht' : 0 < t') (htt : t' ≤ t) :
    (a + b * t) / (a + (b + c) * t) ≤ (a + b * t') / (a + (b + c) * t') := by
  have ht : 0 < t := ht'.trans_le htt
  have hrhs : 0 ≤ (a + b * t') / (a + (b + c) * t') := by positivity
  rcases (show 0 ≤ a + (b + c) * t by positivity).eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    exact hrhs
  rcases (show 0 ≤ a + (b + c) * t' by positivity).eq_or_lt with hD' | hD'
  · exfalso
    have h1 : a = 0 := by nlinarith [mul_nonneg (add_nonneg hb hc) ht'.le]
    have h2 : b + c = 0 := by
      rw [h1, zero_add] at hD'
      exact (mul_eq_zero.1 hD'.symm).resolve_right ht'.ne'
    have : a + (b + c) * t = 0 := by rw [h1, h2]; ring
    linarith
  rw [div_le_div_iff₀ hD hD']
  nlinarith [mul_nonneg (mul_nonneg ha hc) (sub_nonneg.2 htt)]

-- A ratio `N / (N + A)` with `N = α + β t` and `A = γ + δ t` does not increase in `t > 0`
-- when `β γ ≤ α δ`.
private theorem ratio_antitone' {α β γ δ t t' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hcond : β * γ ≤ α * δ) (ht' : 0 < t') (htt : t' ≤ t) :
    (α + β * t) / ((α + β * t) + (γ + δ * t)) ≤
      (α + β * t') / ((α + β * t') + (γ + δ * t')) := by
  have ht : 0 < t := ht'.trans_le htt
  have hrhs : 0 ≤ (α + β * t') / ((α + β * t') + (γ + δ * t')) := by positivity
  rcases (show 0 ≤ (α + β * t) + (γ + δ * t) by positivity).eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    exact hrhs
  rcases (show 0 ≤ (α + β * t') + (γ + δ * t') by positivity).eq_or_lt with hD' | hD'
  · exfalso
    have h1 : α = 0 := by nlinarith [mul_nonneg hβ ht'.le, mul_nonneg hδ ht'.le]
    have h2 : γ = 0 := by nlinarith [mul_nonneg hβ ht'.le, mul_nonneg hδ ht'.le]
    have h3 : β * t' = 0 := by nlinarith [mul_nonneg hβ ht'.le, mul_nonneg hδ ht'.le]
    have h4 : δ * t' = 0 := by nlinarith [mul_nonneg hβ ht'.le, mul_nonneg hδ ht'.le]
    have h5 : β = 0 := (mul_eq_zero.1 h3).resolve_right ht'.ne'
    have h6 : δ = 0 := (mul_eq_zero.1 h4).resolve_right ht'.ne'
    have : (α + β * t) + (γ + δ * t) = 0 := by rw [h1, h2, h5, h6]; ring
    linarith
  rw [div_le_div_iff₀ hD hD']
  nlinarith [mul_nonneg (sub_nonneg.2 hcond) (sub_nonneg.2 htt)]

/-- **The covariate-assisted local false discovery rate is non-decreasing in $p_1$.** Let the
weights $\xi_{klr}$ be nonnegative, let $f_{11}$ be positive and non-increasing on $(0, 1)$, and
let $f_{21}(p_2) \ge 0$ and $f_{31}(x) \ge 0$ at the fixed $p_2$ and $x$. Then
$p_1 \mapsto \mathrm{Lfdr}(p_1, p_2, x)$ is non-decreasing on $(0, 1)$, where
$\mathrm{Lfdr}$ is the covariate-assisted local false discovery rate of the replicability null for
p-values $p_1, p_2$ in two primary studies, a covariate $x$, prior weights $\xi_{klr}$ on the
hidden states and non-null densities $f_{11}, f_{21}, f_{31}$.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "The oracle procedure", the sentence after
Equation (2), which states that the local false discovery rate is non-decreasing in
$(p_{1i}, p_{2i}, x_i)$ when $f_{11}, f_{21}, f_{31}$ are non-increasing densities on $(0, 1)$; here
the weights are any nonnegative numbers, $f_{11}$ is any non-increasing function positive on
$(0, 1)$, $f_{21}$ and $f_{31}$ need only be nonnegative at the fixed points, and the proof is
derived here. -/
theorem covariateLfdr_monotoneOn_p₁ {p₂ x : ℝ} (hξ : ∀ k l r, 0 ≤ ξ k l r)
    (hf₁ : AntitoneOn f₁₁ (Ioo 0 1)) (hf₁pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f₁₁ u)
    (hf₂ : 0 ≤ f₂₁ p₂) (hf₃ : 0 ≤ f₃₁ x) :
    MonotoneOn (fun p₁ => covariateLfdr ξ f₁₁ f₂₁ f₃₁ p₁ p₂ x) (Ioo 0 1) := by
  intro p p_mem q q_mem hpq
  simp only [covariateLfdr_eq]
  have ht' := hf₁pos q q_mem
  have htt : f₁₁ q ≤ f₁₁ p := hf₁ p_mem q_mem hpq
  have key := ratio_antitone
    (a := ξ 0 0 0 + ξ 0 0 1 * f₃₁ x + ξ 0 1 0 * f₂₁ p₂ + ξ 0 1 1 * f₂₁ p₂ * f₃₁ x)
    (b := ξ 1 0 0 + ξ 1 0 1 * f₃₁ x) (c := ξ 1 1 0 * f₂₁ p₂ + ξ 1 1 1 * f₂₁ p₂ * f₃₁ x)
    (by have := hξ 0 0 0; have := hξ 0 0 1; have := hξ 0 1 0; have := hξ 0 1 1; positivity)
    (by have := hξ 1 0 0; have := hξ 1 0 1; positivity)
    (by have := hξ 1 1 0; have := hξ 1 1 1; positivity) ht' htt
  convert key using 2 <;> ring

/-- **The covariate-assisted local false discovery rate is non-decreasing in $p_2$.** Let the
weights $\xi_{klr}$ be nonnegative, let $f_{21}$ be positive and non-increasing on $(0, 1)$, and
let $f_{11}(p_1) \ge 0$ and $f_{31}(x) \ge 0$ at the fixed $p_1$ and $x$. Then
$p_2 \mapsto \mathrm{Lfdr}(p_1, p_2, x)$ is non-decreasing on $(0, 1)$, where
$\mathrm{Lfdr}$ is the covariate-assisted local false discovery rate of the replicability null for
p-values $p_1, p_2$ in two primary studies, a covariate $x$, prior weights $\xi_{klr}$ on the
hidden states and non-null densities $f_{11}, f_{21}, f_{31}$.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "The oracle procedure", the sentence after
Equation (2), which states that the local false discovery rate is non-decreasing in
$(p_{1i}, p_{2i}, x_i)$ when $f_{11}, f_{21}, f_{31}$ are non-increasing densities on $(0, 1)$; here
the weights are any nonnegative numbers, $f_{21}$ is any non-increasing function positive on
$(0, 1)$, $f_{11}$ and $f_{31}$ need only be nonnegative at the fixed points, and the proof is
derived here. -/
theorem covariateLfdr_monotoneOn_p₂ {p₁ x : ℝ} (hξ : ∀ k l r, 0 ≤ ξ k l r)
    (hf₂ : AntitoneOn f₂₁ (Ioo 0 1)) (hf₂pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f₂₁ u)
    (hf₁ : 0 ≤ f₁₁ p₁) (hf₃ : 0 ≤ f₃₁ x) :
    MonotoneOn (fun p₂ => covariateLfdr ξ f₁₁ f₂₁ f₃₁ p₁ p₂ x) (Ioo 0 1) := by
  intro p p_mem q q_mem hpq
  simp only [covariateLfdr_eq]
  have ht' := hf₂pos q q_mem
  have htt : f₂₁ q ≤ f₂₁ p := hf₂ p_mem q_mem hpq
  have key := ratio_antitone
    (a := ξ 0 0 0 + ξ 0 0 1 * f₃₁ x + ξ 1 0 0 * f₁₁ p₁ + ξ 1 0 1 * f₁₁ p₁ * f₃₁ x)
    (b := ξ 0 1 0 + ξ 0 1 1 * f₃₁ x) (c := ξ 1 1 0 * f₁₁ p₁ + ξ 1 1 1 * f₁₁ p₁ * f₃₁ x)
    (by have := hξ 0 0 0; have := hξ 0 0 1; have := hξ 1 0 0; have := hξ 1 0 1; positivity)
    (by have := hξ 0 1 0; have := hξ 0 1 1; positivity)
    (by have := hξ 1 1 0; have := hξ 1 1 1; positivity) ht' htt
  convert key using 2 <;> ring

/-- **The covariate-assisted local false discovery rate is non-decreasing in the covariate.** Let
the weights $\xi_{klr}$ be nonnegative with $\xi_{kl1}\, \xi_{110} \le \xi_{kl0}\, \xi_{111}$ for
every $(k, l) \ne (1, 1)$ (the auxiliary signal goes with the replicable state), let $f_{31}$ be
positive and non-increasing on $(0, 1)$, and let $f_{11}(p_1) \ge 0$ and $f_{21}(p_2) \ge 0$ at
the fixed $p_1$ and $p_2$. Then $x \mapsto \mathrm{Lfdr}(p_1, p_2, x)$ is
non-decreasing on $(0, 1)$, where $\mathrm{Lfdr}$ is the covariate-assisted local false discovery
rate of the replicability null for p-values $p_1, p_2$ in two primary studies, a covariate $x$,
prior weights $\xi_{klr}$ on the hidden states and non-null densities $f_{11}, f_{21}, f_{31}$.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "The oracle procedure", the sentence after
Equation (2), which states that the local false discovery rate is non-decreasing in
$(p_{1i}, p_{2i}, x_i)$ when $f_{11}, f_{21}, f_{31}$ are non-increasing densities on $(0, 1)$; here
the weights are any nonnegative numbers satisfying the condition above, $f_{31}$ is any
non-increasing function positive on $(0, 1)$, $f_{11}$ and $f_{21}$ need only be nonnegative at the
fixed points, and the proof is derived here. -/
theorem covariateLfdr_monotoneOn_x {p₁ p₂ : ℝ} (hξ : ∀ k l r, 0 ≤ ξ k l r)
    (hcond : ∀ k l, ¬(k = 1 ∧ l = 1) → ξ k l 1 * ξ 1 1 0 ≤ ξ k l 0 * ξ 1 1 1)
    (hf₃ : AntitoneOn f₃₁ (Ioo 0 1)) (hf₃pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f₃₁ u)
    (hf₁ : 0 ≤ f₁₁ p₁) (hf₂ : 0 ≤ f₂₁ p₂) :
    MonotoneOn (fun x => covariateLfdr ξ f₁₁ f₂₁ f₃₁ p₁ p₂ x) (Ioo 0 1) := by
  intro p p_mem q q_mem hpq
  simp only [covariateLfdr_eq]
  have ht' := hf₃pos q q_mem
  have htt : f₃₁ q ≤ f₃₁ p := hf₃ p_mem q_mem hpq
  have h00 := hcond 0 0 (by decide)
  have h01 := hcond 0 1 (by decide)
  have h10 := hcond 1 0 (by decide)
  have := hξ 0 0 0; have := hξ 0 0 1; have := hξ 0 1 0; have := hξ 0 1 1
  have := hξ 1 0 0; have := hξ 1 0 1; have := hξ 1 1 0; have := hξ 1 1 1
  have hg : 0 ≤ f₁₁ p₁ * f₂₁ p₂ := mul_nonneg hf₁ hf₂
  have key := ratio_antitone'
    (α := ξ 0 0 0 + ξ 0 1 0 * f₂₁ p₂ + ξ 1 0 0 * f₁₁ p₁)
    (β := ξ 0 0 1 + ξ 0 1 1 * f₂₁ p₂ + ξ 1 0 1 * f₁₁ p₁)
    (γ := ξ 1 1 0 * f₁₁ p₁ * f₂₁ p₂) (δ := ξ 1 1 1 * f₁₁ p₁ * f₂₁ p₂)
    (by positivity) (by positivity) (by positivity) (by positivity) ?_ ht' htt
  · convert key using 2 <;> ring
  · have e1 := mul_le_mul_of_nonneg_right h00 hg
    have e2 := mul_le_mul_of_nonneg_right h01 (mul_nonneg hf₂ hg)
    have e3 := mul_le_mul_of_nonneg_right h10 (mul_nonneg hf₁ hg)
    nlinarith

/-- **The covariate-assisted local false discovery rate can decrease in the covariate.** Take the
weights $\xi_{000} = 0.3$, $\xi_{001} = 0.4$, $\xi_{110} = 0.29$, $\xi_{111} = 0.01$ and
$\xi_{klr} = 0$ for the other states $(k, l, r) \in S = \{0, 1\}^3$, the functions
$f_{11}(u) = f_{21}(u) = f_{31}(u) = 2 (1 - u)$ (non-increasing densities on $(0, 1)$) and
$f_{10} = f_{20} = f_{30} = 1$, the replicability null
$\mathcal H = S \setminus \{(1, 1, 0), (1, 1, 1)\}$, and the primary p-values $p_1 = p_2 = 0.05$.
Then the covariate-assisted local false discovery rate $\mathrm{Lfdr}$, the ratio

$$\mathrm{Lfdr}(p_1, p_2, x) = \frac{\sum_{(k, l, r) \in \mathcal H} \xi_{klr}\, f_{1k}(p_1)\,
f_{2l}(p_2)\, f_{3r}(x)}{\sum_{(k, l, r) \in S} \xi_{klr}\, f_{1k}(p_1)\, f_{2l}(p_2)\,
f_{3r}(x)}$$

is in $(0.4935, 0.4945)$ at the covariate $x = 0.01$ and in $(0.2265, 0.2275)$ at $x = 0.99$.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "The oracle procedure", the eight-group model
and Equation (1), which are stated there for weights of a prior on $S$ and densities on $(0, 1)$;
the weights, densities and values here are derived here. -/
theorem covariateLfdr_not_monotone_x :
    0.4935 < covariateLfdr ![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]]
      (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (1 / 20) (1 / 20)
      (1 / 100) ∧
    covariateLfdr ![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]]
      (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (1 / 20) (1 / 20)
      (1 / 100) < 0.4945 ∧
    0.2265 < covariateLfdr ![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]]
      (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (1 / 20) (1 / 20)
      (99 / 100) ∧
    covariateLfdr ![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]]
      (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u)) (1 / 20) (1 / 20)
      (99 / 100) < 0.2275 := by
  simp only [covariateLfdr_eq]
  norm_num

/-- **The covariate as a feature-specific prior.** For p-values $p_1, p_2$ in two primary
studies, a covariate $x$, weights $\xi_{klr}$ on the hidden states $(k, l, r) \in \{0, 1\}^3$ and
non-null densities $f_{11}, f_{21}, f_{31}$ (the null densities being $f_{j0} = 1$), let
$m(x) = \sum_{k, l, r} \xi_{klr} f_{3r}(x)$ and
$\eta_{kl}(x) = \sum_r \xi_{klr} f_{3r}(x) / m(x)$. Then:

1. the eight-group sum $\sum_{k, l, r} \xi_{klr} f_{1k}(p_1) f_{2l}(p_2) f_{3r}(x)$ divided by
   $m(x)$ is $\sum_{k, l} \eta_{kl}(x)\, f_{1k}(p_1)\, f_{2l}(p_2)$, a four-group mixture of
   $(p_1, p_2)$ with weights $\eta_{kl}(x)$; when $m(x) = 0$ both sides are $0$, with division by
   $0$ read as $0$;
2. if $m(x) \ne 0$, the covariate-assisted local false discovery rate of the
   replicability null $\{(k, l, r) : (k, l) \ne (1, 1)\}$ is the local false discovery rate of that
   four-group mixture for the null $(k, l) \ne (1, 1)$:
   $\mathrm{Lfdr}(p_1, p_2, x) = \sum_{(k, l) \ne (1, 1)} \eta_{kl}(x) f_{1k}(p_1) f_{2l}(p_2) /
   \sum_{k, l} \eta_{kl}(x) f_{1k}(p_1) f_{2l}(p_2)$.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "Motivation to incorporate auxiliary
information", the derivation of $\eta_{kl}$ from Equation (3), which writes the conditional density
of $(p_1, p_2)$ given $x$ as the four-group mixture of item 1, for a prior $\xi$ on the states and
densities on $(0, 1)$ (where the eight-group sum is the density of $(p_1, p_2, x)$ and $m$ that of
$x$); here the weights and the densities are any real numbers and real functions, and item 2 is
derived here. -/
theorem covariateLfdr_eq_fourGroup (ξ : Fin 2 → Fin 2 → Fin 2 → ℝ) (f₁₁ f₂₁ f₃₁ : ℝ → ℝ)
    (p₁ p₂ x : ℝ) :
    (∑ k, ∑ l, ∑ r, ξ k l r * stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂ *
        stateDensity f₃₁ r x) / (∑ k, ∑ l, ∑ r, ξ k l r * stateDensity f₃₁ r x) =
      ∑ k, ∑ l, (∑ r, ξ k l r * stateDensity f₃₁ r x) /
          (∑ k', ∑ l', ∑ r, ξ k' l' r * stateDensity f₃₁ r x) *
        stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂ ∧
    ((∑ k, ∑ l, ∑ r, ξ k l r * stateDensity f₃₁ r x) ≠ 0 →
      covariateLfdr ξ f₁₁ f₂₁ f₃₁ p₁ p₂ x =
        (∑ k, ∑ l, if k = 1 ∧ l = 1 then 0 else
            (∑ r, ξ k l r * stateDensity f₃₁ r x) /
              (∑ k', ∑ l', ∑ r, ξ k' l' r * stateDensity f₃₁ r x) *
            stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂) /
          ∑ k, ∑ l, (∑ r, ξ k l r * stateDensity f₃₁ r x) /
              (∑ k', ∑ l', ∑ r, ξ k' l' r * stateDensity f₃₁ r x) *
            stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂) := by
  constructor
  · simp only [Fin.sum_univ_two, stateDensity_zero, stateDensity_one]
    rcases eq_or_ne (ξ 0 0 0 + ξ 0 0 1 * f₃₁ x + (ξ 0 1 0 + ξ 0 1 1 * f₃₁ x) +
        (ξ 1 0 0 + ξ 1 0 1 * f₃₁ x + (ξ 1 1 0 + ξ 1 1 1 * f₃₁ x))) 0 with h | h
    · simp only [mul_one] at h ⊢
      rw [h]
      simp
    · simp only [mul_one] at h ⊢
      field_simp
  · intro hm
    set M := ∑ k', ∑ l', ∑ r, ξ k' l' r * stateDensity f₃₁ r x with hMdef
    have hN : (∑ k, ∑ l, if k = 1 ∧ l = 1 then 0 else
        (∑ r, ξ k l r * stateDensity f₃₁ r x) / M * stateDensity f₁₁ k p₁ *
          stateDensity f₂₁ l p₂) =
        (∑ k, ∑ l, ∑ r, if k = 1 ∧ l = 1 then 0 else
          ξ k l r * stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂ * stateDensity f₃₁ r x) / M := by
      simp only [Fin.sum_univ_two, stateDensity_zero, stateDensity_one]
      norm_num
      field_simp
    have hD : (∑ k, ∑ l, (∑ r, ξ k l r * stateDensity f₃₁ r x) / M * stateDensity f₁₁ k p₁ *
          stateDensity f₂₁ l p₂) =
        (∑ k, ∑ l, ∑ r, ξ k l r * stateDensity f₁₁ k p₁ * stateDensity f₂₁ l p₂ *
          stateDensity f₃₁ r x) / M := by
      simp only [Fin.sum_univ_two, stateDensity_zero, stateDensity_one]
      field_simp
    rw [covariateLfdr, hN, hD, div_div_div_cancel_right₀ hm]

end Algebra

section Posterior

-- A state's p-value density is measurable when the non-null density is.
private theorem measurable_stateDensity {f : ℝ → ℝ} (hf : Measurable f) (k : Fin 2) :
    Measurable (stateDensity f k) := by
  unfold stateDensity
  split_ifs
  · exact hf
  · exact measurable_const

-- A state's p-value density is positive on `(0, 1)` when the non-null density is.
private theorem stateDensity_pos {f : ℝ → ℝ} (hf : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f u) (k : Fin 2)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < stateDensity f k u := by
  unfold stateDensity
  split_ifs
  · exact hf u hu
  · exact one_pos

/-- **The covariate-assisted local false discovery rate is a posterior probability.** Let $\pi$ be
the measure on the states $s = (k, l, r) \in S = \{0, 1\}^3$ with $\pi\{(k, l, r)\} = \xi_{klr}$,
for weights $\xi_{klr} \ge 0$ summing to $1$; the state marks a non-null effect in primary study 1,
in primary study 2 and in the auxiliary study. Let $f_{11}, f_{21}, f_{31}$ be measurable functions
positive on $(0, 1)$, let $f_{10} = f_{20} = f_{30} = 1$, and for each state $s = (k, l, r)$ let
$\kappa(s)$ be the finite measure on $(0, 1)^3$ with density
$f_{1k}(p_1)\, f_{2l}(p_2)\, f_{3r}(x)$ with respect to Lebesgue measure. When $f_{11}$, $f_{21}$
and $f_{31}$ integrate to $1$ on $(0, 1)$, $\kappa(s)$ is the law of the p-values $(p_1, p_2, x)$
given the state, with independent coordinates. Let $\mathcal H = S \setminus \{(1, 1, 0),
(1, 1, 1)\}$ be the replicability null, let $\kappa^\dagger\pi$ be the posterior kernel of $\kappa$
with respect to $\pi$ (Bayes' rule), and let $\mathrm{Lfdr}$ be the ratio

$$\mathrm{Lfdr}(p_1, p_2, x) = \frac{\sum_{(k, l, r) \in \mathcal H} \xi_{klr}\, f_{1k}(p_1)\,
f_{2l}(p_2)\, f_{3r}(x)}{\sum_{(k, l, r) \in S} \xi_{klr}\, f_{1k}(p_1)\, f_{2l}(p_2)\,
f_{3r}(x)}$$

Then for $\kappa \circ \pi$-almost every $(p_1, p_2, x)$:

1. the posterior probability $\kappa^\dagger\pi(p_1, p_2, x)(\mathcal H)$ of the replicability
   null is $\mathrm{Lfdr}(p_1, p_2, x)$;
2. the posterior probability of the states with $k = l = 1$ is $1 - \mathrm{Lfdr}(p_1, p_2, x)$.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "The oracle procedure", Equation (1), which
defines the local false discovery rate as one minus the posterior probability of
$\theta_1 = \theta_2 = 1$ and states that it equals this ratio, for a prior on the states and
densities on $(0, 1)$, with the three p-values independent given the states, which Equation (3)
assumes; here the measures $\kappa(s)$ are any finite measures with these densities, the non-null
functions are measurable and positive on $(0, 1)$, and the proof is derived here. -/
theorem posterior_eq_covariateLfdr {ξ : Fin 2 → Fin 2 → Fin 2 → ℝ} {f₁₁ f₂₁ f₃₁ : ℝ → ℝ}
    (hξ : ∀ k l r, 0 ≤ ξ k l r) (hξ1 : ∑ k, ∑ l, ∑ r, ξ k l r = 1)
    (hm₁ : Measurable f₁₁) (hm₂ : Measurable f₂₁) (hm₃ : Measurable f₃₁)
    (hf₁ : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f₁₁ u) (hf₂ : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f₂₁ u)
    (hf₃ : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f₃₁ u)
    (π : Measure (Fin 2 × Fin 2 × Fin 2)) [IsFiniteMeasure π]
    (hπ : ∀ s, π {s} = ENNReal.ofReal (ξ s.1 s.2.1 s.2.2))
    (κ : Kernel (Fin 2 × Fin 2 × Fin 2) (ℝ × ℝ × ℝ)) [IsFiniteKernel κ]
    (hκ : ∀ s, κ s = (volume.restrict (Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1))).withDensity
      fun y => ENNReal.ofReal (stateDensity f₁₁ s.1 y.1 * stateDensity f₂₁ s.2.1 y.2.1 *
        stateDensity f₃₁ s.2.2 y.2.2)) :
    ∀ᵐ y ∂(κ ∘ₘ π), (κ†π) y {s | ¬(s.1 = 1 ∧ s.2.1 = 1)} =
        ENNReal.ofReal (covariateLfdr ξ f₁₁ f₂₁ f₃₁ y.1 y.2.1 y.2.2) ∧
      (κ†π) y {s | s.1 = 1 ∧ s.2.1 = 1} =
        ENNReal.ofReal (1 - covariateLfdr ξ f₁₁ f₂₁ f₃₁ y.1 y.2.1 y.2.2) := by
  classical
  set B : Set (ℝ × ℝ × ℝ) := Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1) with hBdef
  have hBm : MeasurableSet B := measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  set ν : Measure (ℝ × ℝ × ℝ) := volume.restrict B with hνdef
  set g : Fin 2 × Fin 2 × Fin 2 → ℝ × ℝ × ℝ → ℝ := fun s y =>
    stateDensity f₁₁ s.1 y.1 * stateDensity f₂₁ s.2.1 y.2.1 * stateDensity f₃₁ s.2.2 y.2.2
    with hgdef
  have hgm : ∀ s, Measurable fun y => ENNReal.ofReal (g s y) := fun s =>
    ((((measurable_stateDensity hm₁ s.1).comp measurable_fst).mul
      ((measurable_stateDensity hm₂ s.2.1).comp (measurable_fst.comp measurable_snd))).mul
        ((measurable_stateDensity hm₃ s.2.2).comp
          (measurable_snd.comp measurable_snd))).ennreal_ofReal
  have hgpos : ∀ s, ∀ y ∈ B, 0 < g s y := by
    intro s y hy
    obtain ⟨h1, h2, h3⟩ : y.1 ∈ Ioo (0 : ℝ) 1 ∧ y.2.1 ∈ Ioo (0 : ℝ) 1 ∧ y.2.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨hy.1, hy.2.1, hy.2.2⟩
    exact mul_pos (mul_pos (stateDensity_pos hf₁ _ h1) (stateDensity_pos hf₂ _ h2))
      (stateDensity_pos hf₃ _ h3)
  set G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun y => ∑ s, π {s} * ENNReal.ofReal (g s y) with hGdef
  have hGm : Measurable G :=
    Finset.measurable_sum _ fun s _ => measurable_const.mul (hgm s)
  -- The measure `κ ∘ₘ π` has density `G` with respect to `ν`.
  have hcomp : κ ∘ₘ π = ν.withDensity G := by
    rw [Measure.comp_eq_sum_of_countable]
    have hGt : G = ∑' s, fun y => π {s} * ENNReal.ofReal (g s y) := by
      funext y
      simp [hGdef, tsum_fintype, Finset.sum_apply]
    have ht := withDensity_tsum (μ := ν) (f := fun s y => π {s} * ENNReal.ofReal (g s y))
      fun s => measurable_const.mul (hgm s)
    rw [hGt, ht]
    congr 1
    funext s
    rw [hκ s, ← withDensity_smul _ (hgm s)]
    rfl
  -- Some state has positive weight.
  obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 2 × Fin 2 × Fin 2, 0 < ξ s.1 s.2.1 s.2.2 := by
    by_contra h
    push Not at h
    have h0 : ∀ k l r, ξ k l r = 0 := fun k l r => le_antisymm (h (k, l, r)) (hξ k l r)
    simp [h0] at hξ1
  have hG0 : ∀ᵐ y ∂ν, G y ≠ 0 := by
    filter_upwards [ae_restrict_mem hBm] with y hy
    refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun s =>
      π {s} * ENNReal.ofReal (g s y)) (fun _ _ => zero_le) (Finset.mem_univ s₀)))
    rw [hπ s₀]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hs₀).ne' (ENNReal.ofReal_pos.2 (hgpos s₀ y hy)).ne'
  have hGtop : ∀ᵐ y ∂ν, G y ≠ ∞ := by
    refine Filter.Eventually.of_forall fun y => ?_
    exact ENNReal.sum_ne_top.2 fun s _ => ENNReal.mul_ne_top (measure_ne_top _ _)
      ENNReal.ofReal_ne_top
  -- The Radon–Nikodym derivatives of the measures `κ s` with respect to `κ ∘ₘ π`.
  have hrn : ∀ s, (κ s).rnDeriv (κ ∘ₘ π) =ᵐ[ν] fun y => (G y)⁻¹ * ENNReal.ofReal (g s y) := by
    intro s
    rw [hcomp]
    have h1 := Measure.rnDeriv_withDensity_right (κ s) ν hGm.aemeasurable hG0 hGtop
    have h2 : (κ s).rnDeriv ν =ᵐ[ν] fun y => ENNReal.ofReal (g s y) := by
      rw [hκ s]
      exact Measure.rnDeriv_withDensity ν (hgm s)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
  have hac : κ ∘ₘ π ≪ ν := hcomp ▸ withDensity_absolutelyContinuous ν G
  have hrn' : ∀ᵐ y ∂(κ ∘ₘ π), ∀ s, (κ s).rnDeriv (κ ∘ₘ π) y =
      (G y)⁻¹ * ENNReal.ofReal (g s y) := hac.ae_le (ae_all_iff.2 hrn)
  have hB' : ∀ᵐ y ∂(κ ∘ₘ π), y ∈ B := hac.ae_le (ae_restrict_mem hBm)
  filter_upwards [posterior_eq_withDensity_of_countable κ π, hrn', hB'] with y hy hy2 hyB
  set H : Set (Fin 2 × Fin 2 × Fin 2) := {s | ¬(s.1 = 1 ∧ s.2.1 = 1)} with hHdef
  have hHm : MeasurableSet H := (Set.toFinite H).measurableSet
  -- Both sides in terms of the real sums `N` and `D`.
  set N : ℝ := ∑ s, if s ∈ H then ξ s.1 s.2.1 s.2.2 * g s y else 0 with hNdef
  set D : ℝ := ∑ s, ξ s.1 s.2.1 s.2.2 * g s y with hDdef
  have hD : 0 < D := by
    refine lt_of_lt_of_le (mul_pos hs₀ (hgpos s₀ y hyB)) ?_
    exact Finset.single_le_sum (f := fun s => ξ s.1 s.2.1 s.2.2 * g s y)
      (fun s _ => mul_nonneg (hξ _ _ _) (hgpos s y hyB).le) (Finset.mem_univ s₀)
  have hGy : G y = ENNReal.ofReal D := by
    rw [hGdef, hDdef, ENNReal.ofReal_sum_of_nonneg fun s _ =>
      mul_nonneg (hξ _ _ _) (hgpos s y hyB).le]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hπ s, ENNReal.ofReal_mul (hξ _ _ _)]
  have hlhs : ∑ s, H.indicator (fun ω => (κ ω).rnDeriv (κ ∘ₘ π) y) s * π {s} =
      (G y)⁻¹ * ENNReal.ofReal N := by
    rw [hNdef, ENNReal.ofReal_sum_of_nonneg fun s _ => by
      split_ifs
      · exact mul_nonneg (hξ _ _ _) (hgpos s y hyB).le
      · exact le_rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ H
    · simp only [hs, ↓reduceIte]
      rw [Set.indicator_of_mem hs, hy2 s, hπ s, mul_assoc,
        ← ENNReal.ofReal_mul (hgpos s y hyB).le, mul_comm (g s y)]
    · simp only [hs, ↓reduceIte]
      rw [Set.indicator_of_notMem hs, zero_mul, ENNReal.ofReal_zero, mul_zero]
  have hreal : covariateLfdr ξ f₁₁ f₂₁ f₃₁ y.1 y.2.1 y.2.2 = N / D := by
    rw [covariateLfdr, hNdef, hDdef]
    simp only [Fintype.sum_prod_type, hgdef, hHdef, Set.mem_ofPred_eq]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun r _ => ?_
      by_cases hkl : k = 1 ∧ l = 1
      · simp [hkl]
      · simp only [hkl, not_false_eq_true, ite_true, ite_false]
        ring
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun r _ => ?_
      ring
  have hN : 0 ≤ N := Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact mul_nonneg (hξ _ _ _) (hgpos s y hyB).le
    · exact le_rfl
  have hfirst : (κ†π) y H = ENNReal.ofReal (covariateLfdr ξ f₁₁ f₂₁ f₃₁ y.1 y.2.1 y.2.2) := by
    rw [hy, withDensity_apply _ hHm, ← lintegral_indicator hHm, lintegral_fintype, hlhs, hGy,
      hreal, ENNReal.ofReal_div_of_pos hD, ENNReal.div_eq_inv_mul]
  refine ⟨hfirst, ?_⟩
  have hcompl : {s : Fin 2 × Fin 2 × Fin 2 | s.1 = 1 ∧ s.2.1 = 1} = Hᶜ := by
    ext s
    simp [hHdef]
  rw [hcompl, prob_compl_eq_one_sub hHm, hfirst, ENNReal.ofReal_sub _ (by rw [hreal]; positivity),
    ENNReal.ofReal_one]

end Posterior

section StepUp

open MathlibExt.Probability.Statistics.MultipleTesting

/-- **The step-up rule on local false discovery rates and its threshold sets.** Let the local
false discovery rates $\ell_1 \le \dots \le \ell_m$ of $m$ features be listed in increasing order,
let $\alpha \ge 0$, and let $\hat k$ be the largest $i$ with $1 \le i \le m$ and
$\frac1i \sum_{j \le i} \ell_j \le \alpha$ ($\hat k = 0$ if there is none): the step-up rule
rejects the first $\hat k$ features. For a threshold $\lambda$, let $R_\lambda$ be the set of
features with $\ell_j \le \lambda$ and let
$\widehat{\mathrm{FDR}}(\lambda) = \sum_{j \in R_\lambda} \ell_j / \max(|R_\lambda|, 1)$
be its estimated false discovery rate. Then:

1. every threshold set $R_\lambda$ with $\widehat{\mathrm{FDR}}(\lambda) \le \alpha$ has at most
   $\hat k$ features;
2. if $\hat k \ge 1$ and $\ell_{\hat k} < \ell_j$ for every $j > \hat k$, the step-up rule rejects
   exactly the threshold set $R_\lambda$ for $\lambda = \ell_{\hat k}$.

Source: Y. Li, Y. Li, H. Ma, Z. Yue and X. Zhang, "Coconut: covariate-assisted composite null
hypothesis testing with applications to replicability analysis of high-throughput experimental
data", *BMC Bioinformatics* 26 (2025), 163, Methods, "Optimal FDR control procedure", which states
that rejecting the features whose estimated local false discovery rate is at most the supremum
$\hat\lambda_m$ of the thresholds $\lambda \in [0, 1]$ with estimated false discovery rate at most
$\alpha$ is equivalent to the step-up procedure that rejects the first $\hat k$; here the two items
above are proved for any real rates in increasing order and any $\alpha \ge 0$, and the proof is
derived here. -/
theorem stepUp_threshold {m : ℕ} {ℓ : Fin m → ℝ} (hℓ : Monotone ℓ) {α : ℝ} (hα : 0 ≤ α) :
    (∀ t : ℝ,
      posteriorExpectedFDR (fun i => 1 - ℓ i) (Finset.univ.filter fun i => ℓ i ≤ t) ≤ α →
      (Finset.univ.filter fun i => ℓ i ≤ t).card ≤ bayesFDRCount (fun i => 1 - ℓ i) α) ∧
    (∀ i : Fin m, (i : ℕ) + 1 = bayesFDRCount (fun i => 1 - ℓ i) α →
      (∀ j : Fin m, i < j → ℓ i < ℓ j) →
      (Finset.univ.filter fun j => ℓ j ≤ ℓ i) =
        firstCalls m (bayesFDRCount (fun i => 1 - ℓ i) α)) := by
  have hanti : Antitone fun i => 1 - ℓ i := fun i j hij => by
    have := hℓ hij
    linarith
  refine ⟨fun t ht => (bayesFDRCount_spec hanti hα).2.1 _ ht, fun i hi hgap => ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, firstCalls, ← hi]
  constructor
  · intro hj
    by_contra hlt
    push Not at hlt
    have hij : i < j := by
      rw [Fin.lt_def]
      omega
    exact absurd hj (not_le.2 (hgap j hij))
  · intro hj
    exact hℓ (Fin.le_def.2 (by omega))

end StepUp

end Domains.Biology.StatisticalGenetics.AssociationTests.CovariateAssistedReplicability
