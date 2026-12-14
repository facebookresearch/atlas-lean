/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MartingaleTransportPlans
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Weak limits of martingale transport plans

The convex order of real probability laws with finite first moment, the test of a coupling
against bounded continuous functions of the first coordinate, and the weak compactness of the
martingale transport plans, alone and together with the plans from finitely supported laws
that converge weakly and lie below the target law in the convex order.

## References

* [M. Beiglböck, P. Henry-Labordère and F. Penkner, *Model-independent bounds for option
  prices: a mass transport approach*][beiglbock2013modelindependent]
* [M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal martingale
  constraints*][beiglbock2016problem]
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings)

namespace WantedExt.Probability.MartingaleTransportPlans

/-- **Convex order.** A measure $\mu$ on $\mathbb R$ is smaller than a measure $\nu$ in the
convex order, $\mu \preceq_C \nu$, when both are Borel probability measures with finite first
moment and, for every convex $\varphi : \mathbb R \to \mathbb R$, the integrals
$\int \varphi\,d\mu$ and $\int \varphi\,d\nu$ are defined in $(-\infty, \infty]$, that is,
$\int \varphi^-\,d\mu < \infty$ and $\int \varphi^-\,d\nu < \infty$, and
$\int \varphi\,d\mu \le \int \varphi\,d\nu$. The integrals are written as
$\int \varphi^+ - \int \varphi^-$ with extended real values.

Source: [M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal
martingale constraints* (§2.2, Definition 2.1, p. 51)][beiglbock2016problem]. The source
states it for finite measures with finite first moment. -/
def ConvexOrder (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
      ∫⁻ x, ENNReal.ofReal (-φ x) ∂μ ≠ ∞ ∧ ∫⁻ x, ENNReal.ofReal (-φ x) ∂ν ≠ ∞ ∧
        ((∫⁻ x, ENNReal.ofReal (φ x) ∂μ : ℝ≥0∞) : EReal) -
            ((∫⁻ x, ENNReal.ofReal (-φ x) ∂μ : ℝ≥0∞) : EReal) ≤
          ((∫⁻ x, ENNReal.ofReal (φ x) ∂ν : ℝ≥0∞) : EReal) -
            ((∫⁻ x, ENNReal.ofReal (-φ x) ∂ν : ℝ≥0∞) : EReal)

/-- **Bounded continuous tests for a martingale transport plan.** For real probability laws
$\mu, \nu$ with finite first moment, a measure $\pi$ on $\mathbb R^2$ is a martingale transport
plan from $\mu$ to $\nu$ if and only if it is a coupling of $\mu$ and $\nu$ and
$\int \Delta(x)(y - x)\,d\pi(x, y) = 0$ for every bounded continuous
$\Delta : \mathbb R \to \mathbb R$.

Source: [M. Beiglböck, P. Henry-Labordère and F. Penkner, *Model-independent bounds for option
prices: a mass transport approach*
(Lemma 2.3, with two marginals, p. 6)][beiglbock2013modelindependent]; [M. Beiglböck and
N. Juillet, *On a problem of optimal transport under marginal martingale constraints*
(§2.1, after (4), p. 51)][beiglbock2016problem]. -/
public theorem_wanted mem_iff_continuous_tests (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    {π : Measure (ℝ × ℝ)} :
    π ∈ (martingaleTransportPlans μ ν hμ hν).val ↔ π ∈ Couplings μ ν ∧
      ∀ Δ : ℝ →ᵇ ℝ, (∫ p, Δ p.1 * (p.2 - p.1) ∂π) = 0

/-- **Weak compactness of the martingale transport plans.** For real probability laws
$\mu, \nu$ with finite first moment, the martingale transport plans from $\mu$ to $\nu$, as
probability measures on $\mathbb R^2$, form a compact set for weak convergence.

Source: [M. Beiglböck, P. Henry-Labordère and F. Penkner, *Model-independent bounds for option
prices: a mass transport approach* (Proposition 2.4, p. 6)][beiglbock2013modelindependent];
[M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal martingale
constraints* (§2.1, p. 51)][beiglbock2016problem]. -/
public theorem_wanted isCompact_martingaleTransportPlans (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ)
    (hν : Integrable id ν) :
    IsCompact {P : ProbabilityMeasure (ℝ × ℝ) |
      (P : Measure (ℝ × ℝ)) ∈ (martingaleTransportPlans μ ν hμ hν).val}

/-- **Weak compactness with approximating finitely supported laws.** Let $\mu, \nu$ be real
probability laws with finite first moment, and let $\mu_n$ be finitely supported probability
laws on $\mathbb R$, given with proofs `hμs n` of their finite first moments, such that
$\mu_n \to \mu$ weakly and $\mu_n \preceq_C \nu$ for every $n$. Then the martingale transport
plans from $\mu$ to $\nu$ together with those from every $\mu_n$ to $\nu$, as probability
measures on $\mathbb R^2$, form a compact set for weak convergence.

Source: [M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal
martingale constraints*
(§2.3, proof of sufficiency in Theorem 2.6, pp. 55–56)][beiglbock2016problem]. The source
takes $\mu_n \to \mu$ weakly in its space of finite measures with finite first moment, which
also requires $\int |x|\,d\mu_n \to \int |x|\,d\mu$ (§2.1); it does not prove the statement for
weak convergence alone. -/
public theorem_wanted isCompact_union_martingaleTransportPlans (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ)
    (hν : Integrable id ν) (μs : ℕ → ProbabilityMeasure ℝ)
    (hfin : ∀ n, ∃ s : Finset ℝ, (μs n : Measure ℝ) (s : Set ℝ)ᶜ = 0)
    (hμs : ∀ n, Integrable id (μs n : Measure ℝ))
    (hlim : Tendsto μs atTop (𝓝 ⟨μ, inferInstance⟩))
    (hcx : ∀ n, ConvexOrder (μs n : Measure ℝ) ν) :
    IsCompact {P : ProbabilityMeasure (ℝ × ℝ) |
      (P : Measure (ℝ × ℝ)) ∈ (martingaleTransportPlans μ ν hμ hν).val ∨
        ∃ n, (P : Measure (ℝ × ℝ)) ∈
          (martingaleTransportPlans (μs n : Measure ℝ) ν (hμs n) hν).val}

/-- **Weak limits of martingale transport plans from approximating laws.** Let $\mu, \nu$ be
real probability laws with finite first moment, and let $\mu_n$ be finitely supported
probability laws on $\mathbb R$, given with proofs `hμs n` of their finite first moments, such
that $\mu_n \to \mu$ weakly and $\mu_n \preceq_C \nu$ for every $n$. Then every sequence of
martingale transport plans $\pi_n$ from $\mu_n$ to $\nu$ has a subsequence converging weakly
to a martingale transport plan from $\mu$ to $\nu$.

Source: [M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal
martingale constraints*
(§2.3, proof of sufficiency in Theorem 2.6, pp. 55–56)][beiglbock2016problem]. The source
takes $\mu_n \to \mu$ weakly in its space of finite measures with finite first moment, which
also requires $\int |x|\,d\mu_n \to \int |x|\,d\mu$ (§2.1); it does not prove the statement for
weak convergence alone. -/
public theorem_wanted exists_subseq_tendsto_mem_martingaleTransportPlans (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ)
    (hν : Integrable id ν) (μs : ℕ → ProbabilityMeasure ℝ)
    (hfin : ∀ n, ∃ s : Finset ℝ, (μs n : Measure ℝ) (s : Set ℝ)ᶜ = 0)
    (hμs : ∀ n, Integrable id (μs n : Measure ℝ))
    (hlim : Tendsto μs atTop (𝓝 ⟨μ, inferInstance⟩))
    (hcx : ∀ n, ConvexOrder (μs n : Measure ℝ) ν) (πs : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (hπs : ∀ n, (πs n : Measure (ℝ × ℝ)) ∈
      (martingaleTransportPlans (μs n : Measure ℝ) ν (hμs n) hν).val) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ProbabilityMeasure (ℝ × ℝ),
      (P : Measure (ℝ × ℝ)) ∈ (martingaleTransportPlans μ ν hμ hν).val ∧
        Tendsto (πs ∘ φ) atTop (𝓝 P)

end WantedExt.Probability.MartingaleTransportPlans
