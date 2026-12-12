/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

/-! # Reproduction number from one-to-one transmission trials -/

@[expose] public section

namespace WantedExt.Biology.OneToOneTransmissionWanted

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Probability.Statistics.ExactTests
open scoped ENNReal Topology

/-- Number of pairs in which infection occurs before recovery. -/
noncomputable def transmissionCount {Ω : Type*} (n : ℕ)
    (infection recovery : Fin n → Ω → ℝ) (ω : Ω) : ℕ := by
  classical
  exact ∑ i, if infection i ω < recovery i ω then 1 else 0

/-- The odds transformation, extended to an infinite reproduction number at probability one. -/
noncomputable def reproductionNumber (p : unitInterval) : ℝ≥0∞ :=
  if (p : ℝ) = 1 then ⊤ else ENNReal.ofReal ((p : ℝ) / (1 - (p : ℝ)))

/-- For `n` pairs, `k` pairs with transmission and `r ∈ [0, ∞]`, the binomial probability
`C(n, k) (r/(r+1))^k (1/(r+1))^(n-k)` of `k` successes in `n` independent trials with success
probability `r/(r+1)`; at `r = ∞` it takes its limit, `1` if `k = n` and `0` otherwise. -/
noncomputable def reproductionLikelihood (n k : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then (if k = n then 1 else 0)
  else (n.choose k : ℝ) * (r.toReal / (r.toReal + 1)) ^ k *
    (1 / (r.toReal + 1)) ^ (n - k)

/-- **Reproduction number from one-to-one transmission trials.** In each closed pair, one
individual is infectious and one is susceptible. The independent exponential infection and
recovery clocks have rates `R₀ > 0` and `1`, respectively. For population size two, the
per-susceptible contact rate `R₀ / (N - 1)` is `R₀`. Independence of the clock pairs models
separate experiments with the same parameter. Transmission means infection before recovery.
The deterministic prerequisite `MathlibExt.Biology.Epidemiology.SIR.IsSolution` supplies the
SIR terminology; the stochastic clock assumptions are stated separately here.

The common transmission probability is `q = R₀ / (R₀ + 1)`, with inverse `R₀ = q / (1 - q)`.
The count has the binomial law and likelihood below. The odds map bijects `[0, 1)` with the
nonnegative reals and extends to a bijection onto the nonnegative extended reals. For `n > 0`,
the unique likelihood maximizer in this parameter closure is `k / (n - k)` when `k < n`, and
infinity when `k = n`; zero successes give the boundary estimate zero. The likelihood at
infinity is its limit along finite parameters. With the Clopper–Pearson limits from
`MathlibExt.Probability.Statistics.ExactTests.ClopperPearson` (whose tail equations, endpoint
conventions, ordering and coverage are proved there), the `R₀` confidence interval is their
image under the same odds map with identical coverage. All-success observations have a finite
lower limit and infinite upper limit; zero successes have lower limit zero. The positive trial
count and confidence level conditions make the estimation and confidence statements
nondegenerate.

Source: H. Nishiura, H.-L. Yen and B. J. Cowling, "Sample size considerations for one-to-one
animal transmission studies of the influenza A viruses", PLoS ONE 8 (2013), e55358,
Materials and Methods, Eqs. (1)–(7) and the text after them,
https://doi.org/10.1371/journal.pone.0055358. The source does not prove that the odds map is
bijective, that the maximum-likelihood maximisers are unique, that the likelihood at infinity
is its limit along finite parameters, or the converse and finiteness endpoint facts (a finite
lower limit for every `k`, lower limit zero only if `k = 0`, upper limit infinite only if
`k = n`). -/
public theorem_wanted reproductionNumber_from_oneToOne_trials
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (infection recovery : Fin n → Ω → ℝ)
    (hInfection : ∀ i, HasLaw (infection i) (expMeasure R₀) μ)
    (hRecovery : ∀ i, HasLaw (recovery i) (expMeasure 1) μ)
    (hClocks : ∀ i, IndepFun (infection i) (recovery i) μ)
    (hPairs : iIndepFun (fun i ω => (infection i ω, recovery i ω)) μ) :
    ∃ q : unitInterval,
      (0 < (q : ℝ) ∧ (q : ℝ) < 1) ∧
      (∀ i, μ.real {ω | infection i ω < recovery i ω} = (q : ℝ)) ∧
      (q : ℝ) = R₀ / (R₀ + 1) ∧
      R₀ = (q : ℝ) / (1 - (q : ℝ)) ∧
      HasLaw (transmissionCount n infection recovery) (binomial n q) μ ∧
      (∀ k : ℕ, k ≤ n →
        μ.real {ω | transmissionCount n infection recovery ω = k} =
          (n.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) ∧
        μ.real {ω | transmissionCount n infection recovery ω = k} =
          (n.choose k : ℝ) * (R₀ / (R₀ + 1)) ^ k * (1 / (R₀ + 1)) ^ (n - k) ∧
        μ.real {ω | transmissionCount n infection recovery ω = k} =
          reproductionLikelihood n k (ENNReal.ofReal R₀)) ∧
      BijOn (fun p : ℝ => p / (1 - p)) (Ico 0 1) (Ici 0) ∧
      Function.Bijective reproductionNumber ∧
      (∀ k : ℕ, k ≤ n →
        ∃ pHat : unitInterval, (pHat : ℝ) = (k : ℝ) / (n : ℝ) ∧
          (∀ p : unitInterval,
            ((∀ p' : unitInterval,
              (binomial n p').real {k} ≤ (binomial n p).real {k}) ↔ p = pHat)) ∧
          reproductionNumber pHat =
            (if k = n then ⊤ else ENNReal.ofReal ((k : ℝ) / ((n : ℝ) - (k : ℝ)))) ∧
          (∀ r : ℝ≥0∞,
            ((∀ r' : ℝ≥0∞,
              reproductionLikelihood n k r' ≤ reproductionLikelihood n k r) ↔
              r = reproductionNumber pHat)) ∧
          Tendsto (fun r : ℝ => reproductionLikelihood n k (ENNReal.ofReal r)) atTop
            (𝓝 (reproductionLikelihood n k ⊤))) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        (∀ k : ℕ, k ≤ n → ∀ p : unitInterval,
          (clopperPearsonLower n k α ≤ (p : ℝ) ∧
            (p : ℝ) ≤ clopperPearsonUpper n k α) ↔
            (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ ≤
              reproductionNumber p ∧
              reproductionNumber p ≤
                reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc n k α⟩)) ∧
        (1 - α ≤ μ.real {ω |
          reproductionNumber
              ⟨_, clopperPearsonLower_mem_Icc n
                (transmissionCount n infection recovery ω) α⟩ ≤
            ENNReal.ofReal R₀ ∧
          ENNReal.ofReal R₀ ≤
            reproductionNumber
              ⟨_, clopperPearsonUpper_mem_Icc n
                (transmissionCount n infection recovery ω) α⟩}) ∧
        (∀ k : ℕ, k ≤ n →
          reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ < ⊤ ∧
          (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ = 0 ↔ k = 0) ∧
          (reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc n k α⟩ = ⊤ ↔ k = n)))

end WantedExt.Biology.OneToOneTransmissionWanted
