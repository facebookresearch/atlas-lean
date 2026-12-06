/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

public section

open scoped ENNReal

namespace PMF

open Classical in
/-- For finite types `α` and `β` of equal cardinality, with `β` linearly ordered,
each element `u` of a nonempty finset `S : Finset α` is the strict minimum, and
also the strict maximum, of `S` under a uniformly random bijection `α ≃ β`
with probability `1 / S.card`. Taking `β = α` gives the same result for
uniformly random permutations of a finite linear order.

Source: R. Motwani and P. Raghavan, *Randomized Algorithms*, Cambridge
University Press, 1995. -/
theorem_wanted toOuterMeasure_uniformFintype_equiv_extremes
    {α β : Type*} [Fintype α] [Fintype β] [LinearOrder β]
    (hcard : Fintype.card α = Fintype.card β)
    (S : Finset α) (hS : S.Nonempty) (u : α) (hu : u ∈ S) :
    letI : Nonempty (α ≃ β) := Fintype.card_eq.mp hcard
    let μ := uniformFintype (α ≃ β)
    μ.toOuterMeasure {σ | ∀ w ∈ S, w ≠ u → σ u < σ w} =
        1 / (S.card : ℝ≥0∞) ∧
      μ.toOuterMeasure {σ | ∀ w ∈ S, w ≠ u → σ w < σ u} =
        1 / (S.card : ℝ≥0∞)

end PMF
