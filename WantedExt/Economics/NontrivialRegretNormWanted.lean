/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import WantedExt.Economics.MenuSupportFunctionsWanted

@[expose] public section

namespace WantedExt.Economics.NontrivialRegretNormWanted

open MeasureTheory
open MathlibExt.Economics.MenuSupportFunctionsWanted (lotterySimplex tangentSphere)

def lotteryUtil (Z : Type*) [Fintype Z] (u p : Z → ℝ) : ℝ :=
  ∑ z, u z * p z

noncomputable def regretValue (Z : Type*) [Fintype Z] (μ : Measure ↥(tangentSphere Z))
    (K : ℝ) (A : Set (Z → ℝ)) : ℝ :=
  sSup ((fun p => ∫ u, (lotteryUtil Z ↑u p -
    K * (sSup ((fun q => lotteryUtil Z ↑u q) '' A) - lotteryUtil Z ↑u p)) ∂μ) '' A)

noncomputable def commitmentUtil (Z : Type*) [Fintype Z]
    (μ : Measure ↥(tangentSphere Z)) : Z → ℝ :=
  fun z => ∫ u, ((↑u : Z → ℝ) z) ∂μ

/-- **Nontrivial regret forces the commitment utility below unit norm.** Let `Z` be a finite set
of prizes, `lotterySimplex Z` the simplex `Δ(Z)`, and `tangentSphere Z` the set
`U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}`. For a Borel probability measure `μ` on `U` and `K ≥ 0`,
`regretValue Z μ K A = max_{p ∈ A} ∫ [u(p) - K (max_{q ∈ A} u(q) - u(p))] μ(du)`
(formalized with `sSup` for the maxima over the menu `A`; attainment is not asserted) and
`commitmentUtil Z μ = ∫ u μ(du)` coordinatewise. If the regret value represents a preference
`Succ` on nonempty closed menus in `Δ(Z)` and the preference has nontrivial regret (some menus
`A ⊂ B` have `A ≻ B`), then the Euclidean norm of the commitment utility is below one:
`Real.sqrt (∑ z, commitmentUtil Z μ z ^ 2) < 1`.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Appendix C.3, Lemma 17 and its proof
(p. 297). -/
theorem_wanted nontrivialRegret_commitmentUtil_norm_lt_one
    (Z : Type*) [Fintype Z]
    (μ : Measure ↥(tangentSphere Z)) [IsProbabilityMeasure μ]
    [BorelSpace ↥(tangentSphere Z)]
    (K : ℝ) (hK : 0 ≤ K)
    (Succ : Set (Z → ℝ) → Set (Z → ℝ) → Prop)
    (hrepr : ∀ A B : Set (Z → ℝ), A.Nonempty → IsClosed A →
      A ⊆ lotterySimplex Z → B.Nonempty → IsClosed B → B ⊆ lotterySimplex Z →
      (Succ A B ↔ regretValue Z μ K A > regretValue Z μ K B))
    (hnontrivial : ∃ A B : Set (Z → ℝ), A.Nonempty ∧ IsClosed A ∧
      A ⊆ lotterySimplex Z ∧ B.Nonempty ∧ IsClosed B ∧ B ⊆ lotterySimplex Z ∧
      A ⊂ B ∧ Succ A B) :
    Real.sqrt (∑ z, commitmentUtil Z μ z ^ 2) < 1

end WantedExt.Economics.NontrivialRegretNormWanted
