/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Transport.SerialTransitLaw
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The residence-time distribution of tanks in series is a gamma distribution

One statement collecting the results of `Domains.Chemistry.Transport.SerialTransitLaw` for
`n = k + 1` equal stirred tanks in series with total mean residence time `τ > 0`: the density,
the gamma law, its distribution function, mean and variance, the tolerance bound and its limit,
the single-tank case, and the change of time unit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Chemistry.Transport

/-- **The residence-time distribution of tanks in series is a gamma distribution.** Let
$n = k + 1 \ge 1$ be the number of equal stirred tanks in series and $\tau > 0$ their total
residence time, and let $\mu$ be the measure on $\mathbb{R}$ with Lebesgue density
`serialTransitDensity k τ`. Then:

* the density is $p(\theta) = (n/\tau)^n\,\theta^{n-1} e^{-n\theta/\tau}/(n-1)!$ for
  $\theta \ge 0$ and $p(\theta) = 0$ for $\theta < 0$;
* it is the gamma density with shape $n$ and rate $n/\tau$, $\mu$ is the gamma law with that
  shape and rate, and $\mu$ is a probability measure;
* for $\theta \ge 0$, $\mu((-\infty, \theta]) = \gamma(n, n\theta/\tau)/\Gamma(n)$, where
  $\gamma(n, x) = \int_0^x t^{n-1} e^{-t}\,dt$;
* the mean of $\mu$ is $\tau$ and its variance is $\tau^2/n$;
* for every $\varepsilon > 0$,
  $\mu(\{t : |t - \tau| \ge \varepsilon\}) \le \min(1, \tau^2/(n\varepsilon^2))$, and this
  bound, as a function of the number of tanks, tends to $0$ as that number tends to infinity,
  with $\tau$ and $\varepsilon$ fixed;
* for $\tau = 1$, $n = 100$ and $\varepsilon = 1/2$ the bound is $1/25$;
* for $n = 1$, $\mu$ is the exponential law with rate $1/\tau$;
* for every $c > 0$, the image of $\mu$ under $t \mapsto c t$ is the gamma law with shape
  $n$ and rate $n/(c\tau)$, with mean $c\tau$ and variance $c^2\tau^2/n$; for every
  $\varepsilon > 0$, the preimage under $t \mapsto c t$ of the event
  $|s - c\tau| \ge c\varepsilon$ is the event $|t - \tau| \ge \varepsilon$, the two events
  have the same probability under the image law and under $\mu$, and the bound
  $\min(1, (c\tau)^2/(n (c\varepsilon)^2))$ equals $\min(1, \tau^2/(n\varepsilon^2))$;
* the image of $\mu$ under $t \mapsto 0 \cdot t$ is the point mass at $0$.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design
Fundamentals*, 2nd edition, seventh printing, Nob Hill Publishing, Section 8.2.5, Equations
8.16, 8.17 and 8.19, pp. 440–441, for the density and its integral
$\gamma(n, n\theta/\tau)/\Gamma(n)$; the source also notes that the distribution
concentrates near $\tau$ as $n$ grows. The gamma identification, the mean and variance,
the tolerance bound and its limit, the example, the single-tank case and the change of unit
are derived here. -/
theorem tanksInSeries_residenceTime_isGamma (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    let n : ℝ := (k : ℝ) + 1
    let μ := serialTransitLaw k τ
    (∀ θ, serialTransitDensity k τ θ =
      if 0 ≤ θ then (n / τ) ^ (k + 1) * θ ^ k * Real.exp (-(n * θ / τ)) / (k.factorial : ℝ)
      else 0) ∧
    serialTransitDensity k τ = gammaPDFReal n (n / τ) ∧
    μ = gammaMeasure n (n / τ) ∧ IsProbabilityMeasure μ ∧
    (∀ θ, 0 ≤ θ →
      cdf μ θ = (∫ s in 0..(n * θ / τ), s ^ k * Real.exp (-s)) / Real.Gamma n) ∧
    (∫ t, t ∂μ) = τ ∧ variance id μ = τ ^ 2 / n ∧
    (∀ ε, 0 < ε → μ.real {t | ε ≤ |t - τ|} ≤ min 1 (τ ^ 2 / (n * ε ^ 2))) ∧
    (∀ ε, 0 < ε →
      Tendsto (fun j : ℕ ↦ min 1 (τ ^ 2 / (((j : ℝ) + 1) * ε ^ 2))) atTop (𝓝 0)) ∧
    min 1 ((1 : ℝ) ^ 2 / ((((99 : ℕ) : ℝ) + 1) * (1 / 2) ^ 2)) = 1 / 25 ∧
    (k = 0 → μ = expMeasure τ⁻¹) ∧
    (∀ c, 0 < c →
      μ.map (fun t ↦ c * t) = gammaMeasure n (n / (c * τ)) ∧
      (∫ t, t ∂μ.map (fun t ↦ c * t)) = c * τ ∧
      variance id (μ.map (fun t ↦ c * t)) = c ^ 2 * τ ^ 2 / n ∧
      ∀ ε, 0 < ε →
        (fun t : ℝ ↦ c * t) ⁻¹' {s | c * ε ≤ |s - c * τ|} = {t | ε ≤ |t - τ|} ∧
        (μ.map (fun t ↦ c * t)).real {s | c * ε ≤ |s - c * τ|} = μ.real {t | ε ≤ |t - τ|} ∧
        min 1 ((c * τ) ^ 2 / (n * (c * ε) ^ 2)) = min 1 (τ ^ 2 / (n * ε ^ 2))) ∧
    μ.map (fun t ↦ 0 * t) = Measure.dirac 0 := by
  intro n μ
  have outside (a e : ℝ) : (Ioo (a - e) (a + e))ᶜ = {t | e ≤ |t - a|} := by
    ext t
    change (¬ (a - e < t ∧ t < a + e)) ↔ e ≤ |t - a|
    rw [← not_lt, abs_lt]
    apply not_congr
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hmoments := serialTransitLaw_moments k hτ
  refine ⟨?_, serialTransitDensity_eq_gammaPDFReal k τ, serialTransitLaw_eq_gamma k τ,
    serialTransitLaw_isProbability k hτ, ?_, hmoments.1, hmoments.2, ?_,
    fun ε hε ↦ (serialTransitLaw_concentration hτ hε).1, by norm_num, ?_, ?_,
    serialTransitLaw_map_zero k hτ⟩
  · intro θ
    by_cases hθ : 0 ≤ θ
    · simp only [serialTransitDensity, ite_eq_left hθ, n]
      field_simp
    · simp [serialTransitDensity, hθ]
  · intro θ hθ
    rw [serialTransitLaw_cdf k hτ hθ, mul_div_right_comm]
  · intro ε hε
    rw [← outside]
    exact serialTransitLaw_outside_le k hτ hε
  · rintro rfl
    change serialTransitLaw 0 τ = expMeasure τ⁻¹
    rw [serialTransitLaw_eq_gamma]
    simp only [CharP.cast_eq_zero, zero_add, one_div]
    rfl
  · intro c hc
    have hmap := serialTransitLaw_map_mul k hτ hc
    have hcτ : 0 < c * τ := mul_pos hc hτ
    have hmc := serialTransitLaw_moments k hcτ
    refine ⟨by rw [hmap, serialTransitLaw_eq_gamma], by rw [hmap, hmc.1],
      by rw [hmap, hmc.2, mul_pow], fun ε hε ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := serialTransitLaw_changeUnit k hτ hε hc
    rw [← outside, ← outside, ← mul_sub, ← mul_add]
    rw [← mul_sub, ← mul_add] at h1 h2
    exact ⟨h1, by rw [hmap]; exact h2, h3⟩

end Chemistry.Transport
