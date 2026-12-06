/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers
public import MathlibExt.Probability.LindebergFeller
public import MathlibExt.Probability.ContinuousMapping
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.SpiderFrechetMeanWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal

/-- A finite spider has one origin and positive-radius points on its labeled legs.
The sum measurable space is the Borel measurable space of its intrinsic metric. -/
abbrev Spider (p : ℕ) := Unit ⊕ (Fin p × {r : ℝ // 0 < r})

def origin (p : ℕ) : Spider p := Sum.inl ()

def radius {p : ℕ} : Spider p → ℝ
  | Sum.inl _ => 0
  | Sum.inr x => x.2.val

/-- The open leg; adjoining `origin p` gives its closed half-line. -/
def leg {p : ℕ} (a : Fin p) : Set (Spider p) :=
  {x | ∃ r : {r : ℝ // 0 < r}, x = Sum.inr (a, r)}

def intrinsicDist {p : ℕ} : Spider p → Spider p → ℝ
  | Sum.inl _, y => radius y
  | x, Sum.inl _ => radius x
  | Sum.inr x, Sum.inr y =>
      if x.1 = y.1 then |x.2.val - y.2.val| else x.2.val + y.2.val

def fold {p : ℕ} (a : Fin p) : Spider p → ℝ
  | Sum.inl _ => 0
  | Sum.inr x => if x.1 = a then x.2.val else -x.2.val

noncomputable def populationObjective {p : ℕ} (Q : Measure (Spider p))
    (x : Spider p) : ℝ :=
  ∫ y, intrinsicDist x y ^ 2 ∂Q

noncomputable def sampleObjective {p : ℕ} (n : ℕ) (ω : ℕ → Spider p)
    (x : Spider p) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intrinsicDist x (ω i) ^ 2

def IsUniqueMinimizer {S : Type*} (F : S → ℝ) (x : S) : Prop :=
  (∀ y, F x ≤ F y) ∧ ∀ y, F y = F x → y = x

noncomputable def imbalance {p : ℕ} (w ν : Fin p → ℝ) (a : Fin p) : ℝ :=
  w a * ν a - ∑ b ∈ Finset.univ.erase a, w b * ν b

/-- **Central limit theorem and stickiness of spider Fréchet means.** For a finite nonempty
spider, a probability law without origin mass and with finite second moment has unique
population and positive-size sample squared-distance minimizers. The coordinates under the
product law are i.i.d. `w` gives the leg probabilities and `ν` their positive conditional
radial means (its value on a zero-weight leg is immaterial).

A positive folded expectation gives eventual membership in that leg and a centered Gaussian
CLT, including the degenerate zero-variance Gaussian. A unique zero folded expectation, with
all other legs strictly negative, gives the positive-part Gaussian limit, its half-mass atom
at zero, and convergence of the exact-origin probabilities to one half. In particular, two
mass-carrying critical legs do not satisfy this unique-critical hypothesis. If all folded
expectations are negative, the sample mean is eventually exactly the origin and its scaled
distance vanishes. Every almost-sure threshold is allowed to depend on the sample path.

Sources: C. Shen, V. Patrangenaru and R. Moore, "A Phylogenetic Trees Analysis of SARS-CoV-2"
(2021), Section 3, Theorem 2 and Corollary 3, https://doi.org/10.48550/arXiv.2106.06918;
T. Hotz et al., "Sticky central limit theorems on open books", Ann. Appl. Probab. 23 (2013),
2238–2258, Proposition 5.6 and the partly sticky CLT, https://doi.org/10.1214/12-AAP899. -/
public theorem_wanted frechet_mean_clt_and_stickiness
    (p : ℕ) (hp : 0 < p) (Q : Measure (Spider p)) [IsProbabilityMeasure Q]
    (h_origin : Q {origin p} = 0)
    (h_second : Integrable (fun x => radius x ^ 2) Q)
    (w ν : Fin p → ℝ) (h_weights : ∀ a, 0 ≤ w a)
    (h_weights_sum : ∑ a, w a = 1) (h_means : ∀ a, 0 < ν a)
    (h_leg_mass : ∀ a, Q (leg a) = ENNReal.ofReal (w a))
    (h_leg_mean : ∀ a, ∫ x in leg a, radius x ∂Q = w a * ν a) :
    let P := Measure.infinitePi (fun _ : ℕ => Q)
    (∀ a, Measurable (fold a) ∧ Integrable (fold a) Q ∧
      Integrable (fun x => fold a x ^ 2) Q ∧
      (∫ x, fold a x ∂Q) = imbalance w ν a) ∧
    ∃ μ : Spider p, ∃ mean : ℕ → (ℕ → Spider p) → Spider p,
      IsUniqueMinimizer (populationObjective Q) μ ∧
      (∀ n, Measurable (mean n)) ∧
      (∀ n, 0 < n → ∀ ω, IsUniqueMinimizer (sampleObjective n ω) (mean n ω)) ∧
      (∀ a, 0 < imbalance w ν a →
        μ ∈ leg a ∧ radius μ = imbalance w ν a ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → mean n ω ∈ leg a) ∧
        ∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n : ℕ => ∫ ω,
            f (Real.sqrt n * (fold a (mean n ω) - fold a μ)) ∂P)
            atTop (𝓝 (∫ z, f z ∂(gaussianReal 0 (variance (fold a) Q).toNNReal)))) ∧
      (∀ a, imbalance w ν a = 0 → (∀ b, b ≠ a → imbalance w ν b < 0) →
        μ = origin p ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
          mean n ω ∈ leg a ∨ mean n ω = origin p) ∧
        variance (fold a) Q = (∫ x, fold a x ^ 2 ∂Q) ∧
        0 < (∫ x, fold a x ^ 2 ∂Q) ∧
        (∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n : ℕ => ∫ ω, f (Real.sqrt n * fold a (mean n ω)) ∂P)
            atTop (𝓝 (∫ z, f (max z 0)
              ∂(gaussianReal 0 (∫ x, fold a x ^ 2 ∂Q).toNNReal)))) ∧
        ((gaussianReal 0 (∫ x, fold a x ^ 2 ∂Q).toNNReal).map (fun z => max z 0))
          {0} = (1 / 2 : ℝ≥0∞) ∧
        Tendsto (fun n : ℕ => (P {ω | mean n ω = origin p}).toReal)
          atTop (𝓝 (1 / 2 : ℝ))) ∧
      ((∀ a, imbalance w ν a < 0) →
        μ = origin p ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → mean n ω = origin p) ∧
        (∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ => Real.sqrt n * intrinsicDist (mean n ω) μ)
            atTop (𝓝 0)) ∧
        ∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n : ℕ => ∫ ω,
            f (Real.sqrt n * intrinsicDist (mean n ω) μ) ∂P) atTop (𝓝 (f 0)))

end WantedExt.Biology.SpiderFrechetMeanWanted
