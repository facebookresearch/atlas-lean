/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Probability.AlternatingRenewalUpTime

open MeasureTheory ProbabilityTheory Filter Topology

/-- The epoch `T n` after `n` cycles; `x k = (U_{k+1}, D_{k+1})`. -/
def renewalEpoch (x : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((x k).1 + (x k).2)

/-- The up intervals of an alternating renewal path. Cycle `n` is down on
`[renewalEpoch x n + (x n).1, renewalEpoch x (n + 1))`. -/
def upTimes (x : ℕ → ℝ × ℝ) : Set ℝ :=
  ⋃ n : ℕ, Set.Ico (renewalEpoch x n) (renewalEpoch x n + (x n).1)

/-- The fraction of `[0, t]` contained in the up set, for positive `t`. -/
noncomputable def upFraction (up : Set ℝ) (t : ℝ) : ℝ :=
  volume.real (Set.Icc 0 t ∩ up) / t

/-- A component started up: zero failure rate makes it always up; zero repair rate makes
its first failure absorbing; otherwise its path alternates up and down. -/
noncomputable def markovUpTimes (failureRate repairRate : ℝ) (x : ℕ → ℝ × ℝ) : Set ℝ :=
  if failureRate = 0 then Set.Ici 0 else if repairRate = 0 then Set.Ico 0 (x 0).1 else upTimes x

/-- For IID nonnegative duration pairs with finite means `m_u`, `m_d` and positive total
mean, the fraction of real time spent up tends almost surely to `m_u / (m_u + m_d)`.
The joint law `p` allows dependence within a pair; `Measure.infinitePi` makes the pairs
independent across cycles. Integrability expresses finiteness of the means, and zero-length
cycles are allowed. Index `k = 0` represents the page's first pair.

For a two-state Markov component started up, independent exponential durations of positive
failure and repair rates `λ`, `μ` give limit `μ / (λ + μ)`. With zero failure rate the component
stays up and its fraction is one for every positive time. With zero repair rate and positive
failure rate, it remains down after its first failure and its fraction tends to zero.

Source: K. Sigman, *Renewal theory, inspection paradox and renewal reward theorem*, Columbia
University (2009), §2, Theorem 2.1, applied with cycle reward equal to the up duration:
http://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RRT.pdf.
The Markov specialization and absorbing cases are the page's derived refinements.
The strong-law prerequisite is
`MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers.tendsto_average_coordinates_ae`. -/
public theorem_wanted alternatingRenewalUpTime :
    (∀ (p : Measure (ℝ × ℝ)) [IsProbabilityMeasure p] (m_u m_d : ℝ)
      (h_nonneg : ∀ᵐ z ∂p, 0 ≤ z.1 ∧ 0 ≤ z.2)
      (h_up_integrable : Integrable (fun z : ℝ × ℝ => z.1) p)
      (h_down_integrable : Integrable (fun z : ℝ × ℝ => z.2) p)
      (h_up_mean : (∫ z, z.1 ∂p) = m_u)
      (h_down_mean : (∫ z, z.2 ∂p) = m_d)
      (h_total_mean : 0 < m_u + m_d),
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => p),
        Tendsto (fun t : ℝ => upFraction (upTimes x) t) atTop (𝓝 (m_u / (m_u + m_d)))) ∧
    (∀ (failureRate repairRate : ℝ) (h_failure : 0 < failureRate) (h_repair : 0 < repairRate),
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => (expMeasure failureRate).prod (expMeasure repairRate)),
        Tendsto (fun t : ℝ => upFraction (markovUpTimes failureRate repairRate x) t) atTop
          (𝓝 (repairRate / (failureRate + repairRate)))) ∧
    (∀ (repairRate : ℝ) (h_repair_nonneg : 0 ≤ repairRate) (x : ℕ → ℝ × ℝ),
      (∀ s : ℝ, 0 ≤ s → s ∈ markovUpTimes 0 repairRate x) ∧
      (∀ t : ℝ, 0 < t → upFraction (markovUpTimes 0 repairRate x) t = 1)) ∧
    (∀ (failureRate : ℝ) (h_failure : 0 < failureRate),
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => (expMeasure failureRate).prod (Measure.dirac 0)),
        (∀ s : ℝ, (x 0).1 ≤ s → s ∉ markovUpTimes failureRate 0 x) ∧
        Tendsto (fun t : ℝ => upFraction (markovUpTimes failureRate 0 x) t) atTop (𝓝 0))

end WantedExt.Probability.AlternatingRenewalUpTime
