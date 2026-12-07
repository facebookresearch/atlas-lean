/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Smoothed complexity

Costs are finite nonnegative real numbers; their expectations and suprema take values in
`ℝ≥0∞`. This permits continuous costs as well as natural-number operation counts and preserves
divergent expectations. Gaussian laws are measures, whereas `TimeM.expectedTime` takes a `PMF`.
`expectedTime_eq_expectedCost` identifies the two expectations for discrete input laws without
changing the prerequisite.

The input dimension at size `n` is specified separately by `N n`. Polynomial smoothed complexity
is bounded at every positive noise scale, with constants and exponents uniform in size and noise.
The majorant `K * (n + 1)^p * (1 + 1 / σ)^q` includes constant terms in both parameters and allows
size zero. Polynomial growth in the input norm is expressed as `K * (1 + ‖x‖)^k`, an equivalent
nonnegative polynomial majorant.

The examples explaining the limit's hypotheses require positive dimension: the cost equal to
one at the origin and zero elsewhere has worst-case cost one but smoothed cost zero for every
positive noise scale. The continuous cost `exp (‖x‖^4)` has infinite Gaussian expectation at every
input for every positive noise scale. These examples do not apply in dimension zero.

Reference: D. A. Spielman and S.-H. Teng, *Smoothed analysis of algorithms: why the simplex
algorithm usually takes polynomial time*, Journal of the ACM 51(3):385–463, 2004.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Cslib.Algorithms.Lean.TimeM

/-- Extended nonnegative cost expectation under a measure. For measurable costs this is their
expectation, including the value `∞` when it diverges. -/
noncomputable def expectedCost {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, c x ∂μ

/-- The measure-based cost expectation agrees with the prerequisite expected running time for
every probability mass function on a space with measurable singletons. -/
theorem expectedTime_eq_expectedCost {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (algo : X → Cslib.Algorithms.Lean.TimeM ℕ Y) (p : PMF X) :
    expectedTime algo p = expectedCost p.toMeasure (fun x ↦ (algo x).time) := by
  rw [expectedTime, PMF.expectENN, expectedCost, ← p.restrict_toMeasure_support,
    lintegral_countable _ p.support_countable]
  simp_rw [PMF.toMeasure_apply_singleton p _ (measurableSet_singleton _), mul_comm]
  exact (tsum_subtype_eq_of_support_subset (by
    intro x hx hzero
    exact hx (by simp [hzero]))).symm

/-- Smoothed complexity at a fixed input size: the supremum over the closed unit ball of the
cost expectation after independent standard Gaussian perturbations, scaled by `σ`. The cost is
assumed measurable when interpreting this definition as an expectation. -/
noncomputable def smoothedComplexity {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → ℝ≥0) (σ : ℝ) : ℝ≥0∞ :=
  ⨆ x : EuclideanSpace ℝ (Fin d), ⨆ (_ : ‖x‖ ≤ 1),
    expectedCost (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun g ↦ c (x + σ • g))

/-- Worst-case cost over normalized inputs at a fixed size. -/
noncomputable def normalizedWorstCase {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → ℝ≥0) : ℝ≥0∞ :=
  ⨆ x : EuclideanSpace ℝ (Fin d), ⨆ (_ : ‖x‖ ≤ 1), (c x : ℝ≥0∞)

/-- Polynomial smoothed complexity for measurable costs at every size, with dimension `N n`.
The bound is uniform over `n : ℕ` and every `σ > 0`. The majorant
`K * (n + 1)^p * (1 + 1 / σ)^q` is equivalent on this domain to a polynomial bound in `n` and
`1 / σ`, including constant terms. -/
def HasPolynomialSmoothedComplexity (N : ℕ → ℕ)
    (c : (n : ℕ) → EuclideanSpace ℝ (Fin (N n)) → ℝ≥0) : Prop :=
  (∀ n, Measurable (c n)) ∧
    ∃ (K : ℝ≥0) (p q : ℕ), ∀ (n : ℕ) (σ : ℝ), 0 < σ →
      smoothedComplexity (c n) σ ≤
        ENNReal.ofReal ((K : ℝ) * ((n : ℝ) + 1) ^ p * (1 + 1 / σ) ^ q)

/-- **Recovery of normalized worst-case complexity.** At each fixed size `n`, let inputs have
finite dimension `N n` and let the nonnegative cost be continuous and polynomially bounded in
the input norm. Its Gaussian smoothed complexity tends to its normalized worst-case cost as
`σ → 0` through positive scales.

Source: D. A. Spielman and S.-H. Teng, *Smoothed analysis of algorithms: why the simplex algorithm
usually takes polynomial time*, Journal of the ACM 51(3):385–463, 2004. Nonnegativity is the
running-cost convention; finite dimension and the size-to-dimension map are explicit here.
Continuity supplies measurability. The null-set spike and exponential-growth examples described
above explain why the two hypotheses cannot be omitted. -/
public theorem_wanted smoothedComplexity_tendsto_normalizedWorstCase
    (N : ℕ → ℕ) (n : ℕ) (c : EuclideanSpace ℝ (Fin (N n)) → ℝ≥0)
    (hcontinuous : Continuous c) (K : ℝ≥0) (k : ℕ)
    (hgrowth : ∀ x, (c x : ℝ) ≤ (K : ℝ) * (1 + ‖x‖) ^ k) :
    Tendsto (smoothedComplexity c) (𝓝[>] (0 : ℝ)) (𝓝 (normalizedWorstCase c))

end Cslib.Algorithms.Lean.TimeM
