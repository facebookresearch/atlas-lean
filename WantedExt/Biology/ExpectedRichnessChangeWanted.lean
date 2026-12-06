/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace WantedExt.Biology.ExpectedRichnessChangeWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence

/-- The number of species with a positive count. -/
def richness (k : ℕ) (counts : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter (fun i => 0 < counts i)).card

/-- The expectation of the number of species present under the sampling measure. -/
noncomputable def expectedRichness (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (counts : Fin k → Ω → ℕ) : ℝ :=
  ∫ ω, (richness k (fun i => counts i ω) : ℝ) ∂μ

/-- The Poisson singleton weight for mean abundance `A t * p i t`. -/
noncomputable def singletonWeight (k : ℕ) (A : ℝ → ℝ) (p : Fin k → ℝ → ℝ)
    (i : Fin k) (t : ℝ) : ℝ :=
  (A t * p i t) * Real.exp (-(A t * p i t))

/-- Under independent Poisson sampling of `k ≥ 1` possible species, with positive,
differentiable expected total abundance `A` and positive, differentiable proportions `p`
summing to one, expected richness has derivative
`(∑ i, w i) * A' / A + ∑ i, w i * p' i / p i`. Here `w i` is the probability of
exactly one individual of species `i`. The two terms give the contributions of abundance
change at fixed proportions and of composition change, respectively.

The parameter set `s` is open, covering the source's open interval. Each time has its own
probability space and measure; no joint law across times is assumed. Counts are natural
numbers, and their real casts have the Poisson laws of means `A t * p i t`; positivity
ensures that `Real.toNNReal` leaves these means unchanged. Richness is the expectation
of the actual number of positive counts in this model, without conditioning on sample size.

Source: H. Shimadzu, "On species richness and rarefaction: size- and coverage-based techniques
quantify different characteristics of richness change in biodiversity",
Journal of Mathematical Biology 77 (2018), 1363–1381, Section 2, Definition 1 and equation (1);
Section 3.1; Section 3.4, equations (7)–(9); Section 5, Lemma 1, Theorem 1 and equation (15),
https://doi.org/10.1007/s00285-018-1255-5. -/
public theorem_wanted hasDerivAt_expectedRichness (k : ℕ) (hk : 1 ≤ k)
    (s : Set ℝ) (hs : IsOpen s) (A : ℝ → ℝ) (p : Fin k → ℝ → ℝ)
    (hA : DifferentiableOn ℝ A s)
    (hp : ∀ i, DifferentiableOn ℝ (p i) s)
    (hA_pos : ∀ t ∈ s, 0 < A t)
    (hp_pos : ∀ t ∈ s, ∀ i, 0 < p i t)
    (hp_sum : ∀ t ∈ s, ∑ i, p i t = 1)
    (Ω : ℝ → Type*) [∀ t, MeasurableSpace (Ω t)]
    (μ : (t : ℝ) → ProbabilityMeasure (Ω t))
    (counts : (t : ℝ) → Fin k → Ω t → ℕ)
    (h_indep : ∀ t ∈ s, iIndepFun (counts t) (μ t : Measure (Ω t)))
    (h_law : ∀ t ∈ s, ∀ i,
      HasLaw (fun ω => (counts t i ω : ℝ))
        (poissonProbMeasure (Real.toNNReal (A t * p i t)) : Measure ℝ)
        (μ t : Measure (Ω t))) :
    ∀ t ∈ s,
      (∀ i, (μ t : Measure (Ω t)).real {ω | counts t i ω = 1} =
        singletonWeight k A p i t) ∧
      HasDerivAt (fun u => expectedRichness k (μ u : Measure (Ω u)) (counts u))
        ((∑ i, singletonWeight k A p i t) * (deriv A t / A t) +
          ∑ i, singletonWeight k A p i t * (deriv (p i) t / p i t)) t

end WantedExt.Biology.ExpectedRichnessChangeWanted
