/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.RarefiedReference
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditional inference for rarefied reference counts

The conditional binomial identity and the level bound below use joint probabilities on each
stratum of observed totals. This avoids dividing by the probability of an impossible stratum.
The level bound also tests against arbitrary measurable events of the trait vector, so it does
not require individual trait values to have positive probability. Only a positive observed
minimum is eligible. The original sampling depths need not be equal or independent of the traits.

Source: B. Brill, A. Amir and R. Heller, arXiv:1904.08937, §2 (Definition 2.1 and (2.2)),
§3 (Propositions 1 and 2), Appendix A (Lemma 1), <https://arxiv.org/abs/1904.08937>.
-/

namespace RarefiedReference

open Finset MeasureTheory ProbabilityTheory

/-- Appendix A, Lemma 1. Fix the categorical law, original depth and observed augmented total
`t`. If `d ≤ t`, the chance of `k` target hits after a uniform draw of `d` distinct positions,
jointly with observing `t`, is the mass of that stratum times the binomial probability.
On fixing all sample totals the common minimum is such a fixed `d`; it is not chosen after
seeing how many hits there are. -/
theorem_wanted conditionalRarefiedCount {C : Type*} [Fintype C] [DecidableEq C]
    (c : Contrast C) (p : PMF C) (hpos : 0 < setMass c.augmented p)
    (n t d k : ℕ) (hd : d ≤ t) :
    multinomialMean p n (fun x ↦ if c.total x = t then
      (drawProbability t (x c.target) d k : ℝ) else 0) =
    multinomialMean p n (fun x ↦ if c.total x = t then 1 else 0) *
      (binomial d (c.targetShare p)).real {k}

/-- Proposition 2, conditional on the latent composition `p`. `ν` is the conditional law
of the original depth at that composition, not an independent or fixed-depth assumption.
Normalizing by the observed total, with zero assigned when it vanishes, multiplies the
population share by the conditional probability of a positive total. -/
theorem_wanted meanNormalizedCount {C : Type*} [Fintype C] [DecidableEq C]
    (c : Contrast C) (p : PMF C) (hpos : 0 < setMass c.augmented p) (ν : PMF ℕ) :
    (∑' n, (ν n).toReal * multinomialMean p n (fun x ↦ (x c.target : ℝ) / max 1 (c.total x))) =
    (c.targetShare p : ℝ) * ∑' n, (ν n).toReal *
      multinomialMean p n (fun x ↦ if 0 < c.total x then 1 else 0)

/-- Conditional level at most `α` for an appropriate test of the rarefied counts against
the traits. Latent observations have the product of a common law `μ`. Given them, original
counts arise from independent categorical trials, and each row is independently subsampled
once. The augmented composition is independent of the trait, original depth, and augmented
mass *jointly*. No independence of the observed response is assumed.

For every vector `t` of observed augmented totals with positive minimum and every measurable
trait event `B`, the probability of rejection on that stratum and event is at most `α` times
their joint probability. Summing over the eligible strata gives level control there. -/
theorem_wanted rarefiedReferenceTest_level {I C Ω T : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype C] [DecidableEq C] [MeasurableSpace Ω] [MeasurableSpace T]
    (c : Contrast C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → PMF C) (n : Ω → ℕ) (y : Ω → T)
    (hp : ∀ a, Measurable (fun w ↦ (p w a).toReal)) (hn : Measurable n) (hy : Measurable y)
    (href : c.IsReference μ p y) (hjoint : c.JointNull μ p y n)
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1) (reject : (I → ℕ) → (I → T) → Bool)
    (hr : ∀ z, Measurable (reject z)) (hcal : OrbitCalibrated reject α)
    (t : I → ℕ) (ht : 0 < commonDepth t) (B : Set (I → T)) (hB : MeasurableSet B) :
    let sample := Measure.pi (fun _ : I ↦ μ)
    let event := {w : I → Ω | (y ∘ w) ∈ B}
    (∫ w in event, matrixMean (p ∘ w) (n ∘ w) (fun x ↦ if (fun i ↦ c.total (x i)) = t then
      (((c.testProbability x (y ∘ w) reject).getD 0 : ℚ) : ℝ) else 0) ∂sample) ≤
    α * ∫ w in event, matrixMean (p ∘ w) (n ∘ w) (fun x ↦
      if (fun i ↦ c.total (x i)) = t then 1 else 0) ∂sample

end RarefiedReference
