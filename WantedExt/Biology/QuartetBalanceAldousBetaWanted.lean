/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Limit law of the quartet balance index under Aldous's beta-splitting model

The centered quartet index converges in Wasserstein distance `d₂`, hence in
distribution, to the unique mean-zero finite-variance fixed point of a
smoothing transform driven by a symmetric beta law.
-/

@[expose] public section

namespace WantedExt.Biology.QuartetBalanceAldousBetaWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)
open scoped ENNReal

/-- The centering constant `(3β + 6) / (7β + 18)` of the quartet index: for
`β ≥ 0`, `𝔼 QIB(Tₙ) / C(n,4)` tends to this value under Aldous's
beta-splitting model. Totalized by real division outside its source domain. -/
noncomputable def quartetCenter (β : ℝ) : ℝ := (3 * β + 6) / (7 * β + 18)

/-- The fixed-point constant `(3β + 6) / (24 * (7β + 18))`, the limit of the
centering per `n⁴`, appearing in the distributional fixed-point equation.
Totalized by real division outside its source domain. -/
noncomputable def quartetFixedConst (β : ℝ) : ℝ :=
  (3 * β + 6) / (24 * (7 * β + 18))

/-- The centered and rescaled quartet index
`Yₙ = n⁻⁴ * (QIB(Tₙ) - ((3β+6)/(7β+18)) * C(n,4))` as a random variable, from
quartet counts `Q`. At `n = 0` real division gives `0`; the source uses
`n ≥ 1`. -/
noncomputable def centeredQuartet {Ω : Type*} (β : ℝ) (Q : ℕ → Ω → ℕ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ((Q n ω : ℝ) - quartetCenter β * (n.choose 4 : ℝ)) / (n : ℝ) ^ 4

/-- The law of the centered quartet index `Yₙ` under `P`, as a probability
measure on `ℝ`. The map of a probability measure is a probability measure
(`MeasureTheory.instIsProbabilityMeasureMap`). -/
noncomputable def quartetLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (β : ℝ) (Q : ℕ → Ω → ℕ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨Measure.map (centeredQuartet β Q n) P, inferInstance⟩

/-- Aldous's beta-splitting mass for the root split `Lₙ = i`: the
beta-binomial mass `BetaBinomial(n-2, β+1, β+1)` at `i - 1`, and `0` outside
`1 ≤ i ≤ n - 1`. This is the index-shifted splitting law of the source. -/
noncomputable def aldousSplitMass (β : ℝ) (n i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (if 1 ≤ i ∧ i ≤ n - 1 then betaBinomialPMF (n - 2) (β + 1) (β + 1) (i - 1)
      else 0)

/-- The quartet toll `C(i,2) * C(n-i,2)`: balanced quartets with two leaves on
each side of a root split of sizes `i` and `n - i`. -/
noncomputable def quartetToll (n i : ℕ) : ℝ :=
  ((i.choose 2 * (n - i).choose 2 : ℕ) : ℝ)

/-- The fixed-point map
`(τ, y', y'') ↦ τ⁴y' + (1-τ)⁴y'' + c(τ⁴ + (1-τ)⁴) - c + τ²(1-τ)²/4` with
`c = quartetFixedConst β`, applied to a beta-distributed split proportion and
two independent copies of the limit law. -/
noncomputable def quartetFixedMap (β : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun t =>
    t.1 ^ 4 * t.2.1 + (1 - t.1) ^ 4 * t.2.2
      + quartetFixedConst β * (t.1 ^ 4 + (1 - t.1) ^ 4)
      - quartetFixedConst β + 1 / 4 * t.1 ^ 2 * (1 - t.1) ^ 2

/-- A law `𝒬` is a quartet fixed point for `β` when it satisfies the
distributional equation of Theorem 4.1: the image of
`Beta(β+1,β+1) × 𝒬 × 𝒬` under `quartetFixedMap β` equals `𝒬`, with the
product measure encoding independence of `τ, Y', Y''`. It additionally has
mean zero and finite second moment (hence finite variance). -/
def IsQuartetFixedPoint (Q : ProbabilityMeasure ℝ) (β : ℝ) : Prop :=
  Measure.map (quartetFixedMap β)
        ((betaMeasure (β + 1) (β + 1)).prod ((Q : Measure ℝ).prod (Q : Measure ℝ)))
      = (Q : Measure ℝ)
    ∧ ∫ x, x ∂(Q : Measure ℝ) = 0
    ∧ Integrable (fun x => x ^ 2) (Q : Measure ℝ)

/-- **Limit law of the quartet balance index under Aldous's beta-splitting
model.** For `β ≥ 0`, let `Tₙ` be Aldous's beta-splitting tree on `n` leaves:
the quartet count is `0` for `n ≤ 3` (the source's `Y₁ = Y₂ = Y₃ = 0`
convention, `hbase`), and for `n ≥ 4` it satisfies
`QIB(Tₙ) = QIB(T_{Lₙ}) + QIB(T_{n-Lₙ}) + C(Lₙ,2)C(n-Lₙ,2)` in law with
independent subtrees, where the root split `Lₙ` takes values `1 ≤ i ≤ n - 1`
with the beta-binomial masses `aldousSplitMass β n i` (`hrec`; at `n = 4` the
recursion gives `QIB(T₄) = 1` exactly on the `2|2` split). Then the centered
index `Yₙ = n⁻⁴(QIB(Tₙ) - ((3β+6)/(7β+18)) C(n,4))` converges in the
Wasserstein metric `d₂`, hence in distribution, to a limit whose law `𝒬` is
the unique mean-zero finite-variance fixed point of
`Y =d τ⁴Y' + (1-τ)⁴Y'' + c(τ⁴+(1-τ)⁴) - c + τ²(1-τ)²/4` with
`τ ~ Beta(β+1,β+1)` independent of `Y', Y'' ~ 𝒬`. Measurability of the
count process is a supplied source-backed condition; the
Wasserstein-to-weak implication is
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.tendsto_of_tendsto_wasserstein`.

Sources: K. Bartoszek, "Limit distribution of the quartet balance index for
Aldous's (β ≥ 0)-model", Applicationes Mathematicae 47 (2020), 29–44,
https://doi.org/10.4064/am2385-6-2019, Theorem 4.1; arXiv version
https://doi.org/10.48550/arXiv.1803.02136, Section 2, Theorems 3.1 and 4.1. -/
public theorem_wanted tendsto_centeredQuartet_aldousBeta
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : ℝ) (hβ : 0 ≤ β)
    (Q : ℕ → Ω → ℕ)
    (hQmeas : ∀ n : ℕ, Measurable (Q n))
    (hbase : ∀ n : ℕ, n ≤ 3 → ∀ᵐ ω ∂P, Q n ω = 0)
    (hrec : ∀ n : ℕ, 4 ≤ n →
      Measure.map (fun ω => (Q n ω : ℝ)) P =
        Measure.sum fun i : ℕ =>
          aldousSplitMass β n i •
            Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll n i)
              ((Measure.map (fun ω => (Q i ω : ℝ)) P).prod
                (Measure.map (fun ω => (Q (n - i) ω : ℝ)) P))) :
    ∃ Q_ : ProbabilityMeasure ℝ,
      Tendsto (fun n => wasserstein 2 (quartetLaw P β Q n) Q_) atTop (𝓝 0)
        ∧ Tendsto (fun n => quartetLaw P β Q n) atTop (𝓝 Q_)
        ∧ IsQuartetFixedPoint Q_ β
        ∧ ∀ Q' : ProbabilityMeasure ℝ, IsQuartetFixedPoint Q' β → Q' = Q_

end WantedExt.Biology.QuartetBalanceAldousBetaWanted
