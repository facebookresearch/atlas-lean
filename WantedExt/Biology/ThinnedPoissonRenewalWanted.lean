/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Poisson renewal likelihood with exact proportional reporting

The complete-data maximum likelihood estimate and its reporting-corrected form.
-/

@[expose] public section

namespace WantedExt.Biology.ThinnedPoissonRenewalWanted

open scoped BigOperators NNReal

/-- The renewal exposure on day t, Λ_t = Σ_{j=1}^{min(k,t)} p_j N_{t-j}: the
serial-interval-weighted count of earlier cases, the initial cases N_0 included and no cases
before day 0. -/
noncomputable def renewalExposure (k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ) (t : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.Icc 1 (min k t), p j * N (t - j)

/-- Likelihood conditional on the initial count `N 0`, formed from successive conditional
Poisson masses with mean `R * renewalExposure k p N t`. Each rate uses the realized past;
the daily counts need not be unconditionally independent. -/
noncomputable def renewalLikelihood (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ) (R : ℝ≥0) : ℝ :=
  ∏ t ∈ Finset.Icc 1 T,
    (ProbabilityTheory.poissonMeasure (R * renewalExposure k p N t)).real {N t}

/-- Λ̃_t = Σ_{j=1}^{min(k,t)} p_j M_{t-j}/q_{t-j}, the renewal exposure with each count replaced by
the observed count over its reporting fraction (day 0 included). -/
noncomputable def reportedExposure (k : ℕ) (p : ℕ → ℝ≥0) (M q : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (min k t), (p j : ℝ) * (M (t - j) / q (t - j))

/-- Likelihood after exact proportional reporting correction: the product over t = 1, …, T of
exp(−R L_t) (R L_t)^(M_t/q_t) / ⌊M_t/q_t⌋!, with L_t the reported exposure. On the reporting
hypothesis, `M t / q t` is the natural count `N t`, so the natural floor in the factorial is exact.
Outside that domain this totalized expression has no asserted likelihood interpretation. -/
noncomputable def reportedLikelihood (T k : ℕ) (p : ℕ → ℝ≥0) (M q : ℕ → ℝ) (R : ℝ) : ℝ :=
  ∏ t ∈ Finset.Icc 1 T,
    Real.exp (-(R * reportedExposure k p M q t)) *
      (R * reportedExposure k p M q t) ^ (M t / q t) / (Nat.factorial ⌊M t / q t⌋₊ : ℝ)

/-- **Poisson renewal likelihood and its reporting-corrected maximum likelihood estimator.**
In the initial outbreak model with homogeneous mixing and unlimited susceptibles, the
serial-interval probabilities are nonnegative and sum to one on days `1, …, k`. The conditional
Poisson model is encoded by `renewalLikelihood`, whose means depend on the realized past.
For known serial intervals and positive total renewal exposure, the ratio of total new cases
on days `1, …, T` to total exposure maximizes this likelihood over all `R ≥ 0`, including zero.
If `p 1 = 1`, it reduces to the generation-grouped branching-process estimator.

With known positive reporting fractions and the exact relation `M t = q t * N t`, corrected
counts are integral, the substituted means and likelihood agree with the complete-data
ones, and the corrected ratio is the same maximizing estimator. Reporting assumptions cover
day zero because the initial cases contribute to the means. Observed values are real so that
exact proportional reporting does not impose an additional divisibility restriction.

Source: Laura F. White and Marcello Pagano, "Reporting errors in infectious disease outbreaks,
with an application to Pandemic Influenza A/H1N1", Epidemiologic Perspectives & Innovations
7:12 (2010), Methods, equations (1)–(3) and "Estimation of R₀",
https://doi.org/10.1186/1742-5573-7-12. -/
public theorem_wanted renewalLikelihood_max_reporting (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hp : ∑ j ∈ Finset.Icc 1 k, p j = 1)
    (hExposure : 0 < ∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t) :
    let Rhat : ℝ≥0 := (∑ t ∈ Finset.Icc 1 T, (N t : ℝ≥0)) /
      (∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t)
    (∀ R : ℝ≥0,
      renewalLikelihood T k p N R =
        ∏ t ∈ Finset.Icc 1 T,
          Real.exp (-(R * renewalExposure k p N t : ℝ≥0)) *
            (R * renewalExposure k p N t : ℝ≥0) ^ N t / (Nat.factorial (N t) : ℝ)) ∧
    (∀ R : ℝ≥0, renewalLikelihood T k p N R ≤ renewalLikelihood T k p N Rhat) ∧
    (p 1 = 1 → (Rhat : ℝ) = (∑ t ∈ Finset.Icc 1 T, (N t : ℝ)) /
      (∑ t ∈ Finset.Icc 1 T, (N (t - 1) : ℝ))) ∧
    (∀ (M q : ℕ → ℝ), (∀ t ≤ T, 0 < q t) →
      (∀ t ≤ T, M t = q t * (N t : ℝ)) →
      let Rtilde := (∑ t ∈ Finset.Icc 1 T, M t / q t) /
        (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t)
      (∀ t ≤ T, M t / q t = (N t : ℝ) ∧ ⌊M t / q t⌋₊ = N t) ∧
      (∀ t ∈ Finset.Icc 1 T,
        reportedExposure k p M q t = (renewalExposure k p N t : ℝ)) ∧
      0 < (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t) ∧
      0 ≤ Rtilde ∧ Rtilde = (Rhat : ℝ) ∧
      (∀ R : ℝ≥0, reportedLikelihood T k p M q R = renewalLikelihood T k p N R) ∧
      (∀ R : ℝ≥0,
        reportedLikelihood T k p M q R ≤ reportedLikelihood T k p M q Rtilde))

end WantedExt.Biology.ThinnedPoissonRenewalWanted
