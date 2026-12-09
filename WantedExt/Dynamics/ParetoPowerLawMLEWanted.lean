/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Distributions.Pareto

/-!
# Continuous Pareto power-law maximum likelihood estimator: wanted result

Planned statement: strict concavity of the Pareto log-likelihood and the Hill–Pareto MLE.
-/

@[expose] public section

namespace WantedExt.Dynamics.ParetoPowerLawMLE

open Set
open scoped BigOperators

/-- **Continuous Pareto power-law maximum likelihood estimator.** Fix a lower cutoff
`xmin > 0` and `n ≥ 1` observations `xᵢ ≥ xmin` with `max xᵢ > xmin`, from the continuous
Pareto density `p_α(x) = (α - 1) / xmin * (x / xmin) ^ (-α)` for `α > 1`. Then the
log-likelihood `ℓ(α) = ∑ i, log (p_α (xᵢ))` is strictly concave on `(1, ∞)` and attains its
unique global maximum on `(1, ∞)` at the Hill–Pareto MLE `α̂ = 1 + n / Sₙ ∈ (1, ∞)`, where
`Sₙ = ∑ i, log (xᵢ / xmin)`. The sources give the estimator `α̂`; they do not prove that `ℓ`
is strictly concave or that its maximum on `(1, ∞)` is unique.

Sources: B. M. Hill, *A simple general approach to inference about the tail of a
distribution*, The Annals of Statistics 3 (1975), no. 5, 1163–1174, Equation (7)
(https://doi.org/10.1214/aos/1176343247); A. Clauset, C. R. Shalizi, and M. E. J. Newman,
*Power-law distributions in empirical data*, SIAM Review 51 (2009), no. 4, 661–703,
Section 3.1, Equation (3.1) (https://doi.org/10.1137/070710111).
-/
theorem_wanted pareto_power_law_mle {n : ℕ} (x : Fin n → ℝ) (xmin : ℝ)
    (hn : 0 < n) (hxmin : 0 < xmin)
    (hx : ∀ i, xmin ≤ x i) (hmax : ∃ i, xmin < x i) :
    StrictConcaveOn ℝ (Ioi (1 : ℝ))
        (fun α => ∑ i, Real.log (ProbabilityTheory.paretoPDFReal xmin (α - 1) (x i))) ∧
      IsMaxOn
        (fun α => ∑ i, Real.log (ProbabilityTheory.paretoPDFReal xmin (α - 1) (x i)))
        (Ioi (1 : ℝ)) (1 + (n : ℝ) / ∑ i, Real.log (x i / xmin)) ∧
      (1 + (n : ℝ) / ∑ i, Real.log (x i / xmin)) ∈ Ioi (1 : ℝ) ∧
      ∀ β ∈ Ioi (1 : ℝ),
        IsMaxOn
          (fun α => ∑ i, Real.log (ProbabilityTheory.paretoPDFReal xmin (α - 1) (x i)))
          (Ioi (1 : ℝ)) β →
          β = 1 + (n : ℝ) / ∑ i, Real.log (x i / xmin)

end WantedExt.Dynamics.ParetoPowerLawMLE
