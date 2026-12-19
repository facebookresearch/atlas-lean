/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory

namespace MathlibExt.Economics.RegretAdditiveEUWanted

def lotterySimplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

def tangentSphere (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1}

noncomputable def supportFunction (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) :
    (Z → ℝ) → ℝ :=
  fun u => sSup ((fun p => ∑ z, u z * p z) '' A)

/-- **Every regret representation is an additive expected-utility representation.**
Let `Z` be a finite set with `|Z| ≥ 2`, `lotterySimplex Z` the simplex `Δ(Z)`,
`tangentSphere Z` the set `U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}`, and
`supportFunction Z A u = max_{p ∈ A} ∑ z, u z * p z` (as `sSup`).
If `(μ, K)` is a regret representation with `K ≥ 0`, `μ` a Borel probability
measure on `U`, and value function `V` satisfying
`V A = max_{p ∈ A} ∫_U [u(p) - K (max_{q ∈ A} u(q) - u(p))] μ(du)`
for every nonempty closed menu `A ⊆ Δ(Z)` (with `u(p) = ∑ z, u z * p z`
and both maxima as `sSup`), then there is a finite signed Borel measure `ν`
on `U` (a `SignedMeasure`, hence countably additive with finite variation)
with `V A = ∫_U max_{p ∈ A} u(p) ν(du)` for every such menu `A`
(vector integral `∫ᵛ`).

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Section 3.1, Lemma 1 and its
proof (equation (4) is the rearranged regret representation). -/
theorem_wanted regretAdditiveEU_representation
    (Z : Type*) [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z)
    (μ : Measure ↥(tangentSphere Z)) [IsProbabilityMeasure μ]
    (K : ℝ) (hK : 0 ≤ K)
    (V : Set (Z → ℝ) → ℝ)
    (hV : ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      V A = sSup ((fun p : Z → ℝ => ∫ u, ((∑ z, (u : Z → ℝ) z * p z) -
        K * (supportFunction Z A (u : Z → ℝ) - ∑ z, (u : Z → ℝ) z * p z)) ∂μ) '' A)) :
    ∃ ν : SignedMeasure ↥(tangentSphere Z),
      ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
        V A = ∫ᵛ u, supportFunction Z A (u : Z → ℝ) ∂•ν

end MathlibExt.Economics.RegretAdditiveEUWanted
