/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.OptimalStopping.SingleThresholdProphet
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- The reward from the first observation strictly above `τ`, or equal to `τ` with its
coin showing `true`, and zero if none is accepted. Rejected observations are replaced by
`τ - 1`, which is strictly below the acceptance cutoff. -/
noncomputable def randomizedSingleThresholdReward {Ω : Type*} {n : ℕ}
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω × (Fin n → Bool)) : ℝ :=
  singleThresholdReward
    (fun i η => if τ < X i η.1 ∨ (X i η.1 = τ ∧ η.2 i = true)
      then X i η.1 else τ - 1) (Ici τ) ω

/-- **I.i.d. prophet inequality with one randomized threshold.** Given a positive horizon `n` and
independent, identically distributed, measurable, almost surely nonnegative real observations,
there exist a threshold `τ ≥ 0` and a tie probability `p ∈ [0, 1]` such that accepting the first
value strictly above `τ`, or equal to `τ` when an independent probability-`p` coin shows heads,
accepts nothing with probability exactly `exp(-1) = 1/e` and earns expected reward at least
`(1 - exp(-1))` times the expected maximum. The same `τ` and `p` satisfy both conclusions.
For a continuous common CDF, the probability that the maximum is at most `τ` is `exp(-1)`.

The product Bernoulli law supplies mutually independent coins independent of the observations.
Expectations are nonnegative extended integrals, so no finite-mean or continuity hypothesis is
imposed on the common law; atoms and infinite expectations are included.

Sources: S. Ehsani, M. Hajiaghayi, T. Kesselheim and S. Singla, *Prophet Secretary for
Combinatorial Auctions and Matroids*, SODA 2018, §5, Theorem 19 and footnote 4;
J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld, *Recent Developments in
Prophet Inequalities*, ACM SIGecom Exchanges 17(1), 2018, pp. 61–70, §4. -/
theorem_wanted iid_randomized_threshold_prophet_inequality {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (ν : Measure ℝ) (hlaw : ∀ i, μ.map (X i) = ν)
    (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∃ p : Icc (0 : ℝ) 1,
      let ρ := μ.prod (Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
      let M := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
      ρ {ω | ∀ i, ¬(τ < X i ω.1 ∨ (X i ω.1 = τ ∧ ω.2 i = true))} =
          ENNReal.ofReal (Real.exp (-1)) ∧
        ENNReal.ofReal (1 - Real.exp (-1)) * (∫⁻ ω, ENNReal.ofReal (M ω) ∂μ) ≤
          ∫⁻ ω, ENNReal.ofReal (randomizedSingleThresholdReward X τ ω) ∂ρ ∧
        (Continuous (cdf ν) → μ {ω | M ω ≤ τ} = ENNReal.ofReal (Real.exp (-1)))

end ProbabilityTheory

end
