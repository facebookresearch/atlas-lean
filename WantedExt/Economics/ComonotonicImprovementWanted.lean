/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Economics.ComonotonicImprovement

/-- Every finite allocation of a nonnegative square-integrable aggregate on a nonatomic
probability space admits a comonotonic allocation of the same aggregate whose coordinates
are dominated by the original coordinates in convex order. Atomlessness means that every
measurable set of positive measure contains a measurable subset of strictly smaller positive
measure. Convex order means equal expectations and smaller expected positive-part excesses
at every nonnegative retention.
Comonotonicity means equality of the joint distribution with the vector of marginal
quantiles evaluated at one common uniform random variable on the same probability space.
The quantiles are generalized inverses of the marginal cumulative distribution functions;
values outside `(0, 1)` are irrelevant to the joint distribution.

Nonnegativity and allocation identities hold almost everywhere. `MemLp` includes almost
everywhere strong measurability. The family is indexed by `Fin n`, allowing `n = 0` with
an empty sum.

Source: M. Denuit, J. Dhaene, M. Ghossoub and C. Y. Robert,
[*Comonotonicity and Pareto optimality, with application to collaborative insurance*]
(https://doi.org/10.1016/j.insmatheco.2024.11.001),
Insurance: Mathematics and Economics 120:1–16 (2025), Sections 2.1 and 2.3,
Definition 2.1 and Theorem 3.1. -/
public theorem_wanted comonotonicImprovement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hP_atomless : ∀ A : Set Ω, MeasurableSet A → 0 < P A →
      ∃ B ⊆ A, MeasurableSet B ∧ 0 < P B ∧ P B < P A)
    (n : ℕ) (S : Ω → ℝ) (X : Fin n → Ω → ℝ)
    (hS_nonneg : ∀ᵐ ω ∂P, 0 ≤ S ω) (hS_memLp : MemLp S 2 P)
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (hX_memLp : ∀ i, MemLp (X i) 2 P)
    (hX_sum : ∀ᵐ ω ∂P, ∑ i, X i ω = S ω) :
    ∃ Y : Fin n → Ω → ℝ,
      (∀ i, ∀ᵐ ω ∂P, 0 ≤ Y i ω) ∧
      (∀ i, MemLp (Y i) 2 P) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = S ω) ∧
      (∃ U : Ω → ℝ,
        MeasureTheory.pdf.IsUniform U (Set.Ioo (0 : ℝ) 1) P volume ∧
        IdentDistrib (fun ω i => Y i ω)
          (fun ω i => sInf {x : ℝ | U ω ≤ cdf (P.map (Y i)) x}) P P) ∧
      (∀ i, (∫ ω, Y i ω ∂P) = (∫ ω, X i ω ∂P) ∧
        ∀ d : ℝ, 0 ≤ d →
          (∫ ω, max (Y i ω - d) 0 ∂P) ≤ (∫ ω, max (X i ω - d) 0 ∂P))

end WantedExt.Economics.ComonotonicImprovement
