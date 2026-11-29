/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Wait-and-see, here-and-now and fixed decisions

For a finite scenario distribution on real vectors with nonnegative weights summing to one,
compare the wait-and-see, here-and-now and fixed-decision values of a real objective on a common
finite nonempty feasible set. The comparison gives the nonnegativity of the value of perfect
information and of the value of the stochastic solution, for both minimization and maximization.

## References

* John R. Birge and François Louveaux, *Introduction to Stochastic Programming*, Springer (1997),
  Chapter 4, “The Value of Information and the Stochastic Solution,” pp. 137–152,
  §4.1, equations (1.2)–(1.3), and §4.2.
  https://doi.org/10.1007/0-387-22618-4_4
-/

public section

namespace MathlibExt.Probability.Decision.ValueOfInformation

/-- **Wait-and-see, here-and-now and fixed decisions.** Let `X` be a finite nonempty feasible
set common to all scenarios, and let `s` be real vectors of dimension `d` indexed by a finite
type, with probabilities `p` nonnegative and summing to one. Write `mean` for the weighted mean
scenario and `expected x` for the expected real objective of a fixed decision `x`.

For minimization, the expected scenario-wise minimum `wsMin` is at most the minimum expected
cost `hnMin`, which is at most `expected x` for every `x ∈ X`. The expected value of perfect
information `hnMin - wsMin` is nonnegative. For every `x ∈ X` minimizing `C · mean` on `X`,
the value of the stochastic solution `expected x - hnMin` is nonnegative.

For maximization, the inequalities reverse using scenario-wise and expected maxima. The gaps
are `wsMax - hnMax` and, for every `x ∈ X` maximizing `C · mean` on `X`, `hnMax - expected x`,
both nonnegative. Zero-weight scenarios and ties among mean-scenario optima are allowed.

The wait-and-see and here-and-now formulas follow Birge and Louveaux, *Introduction to
Stochastic Programming* (1997), §4.1, equations (1.2)–(1.3); §4.2 evaluates an optimizer at the
mean scenario under the original distribution. Here the comparisons use a fixed finite set
and real objectives, without scenario-dependent feasibility or a recourse model. -/
theorem wait_and_see_here_and_now {α Ω : Type*} [Fintype Ω] {d : ℕ}
    (X : Finset α) (hX : X.Nonempty) (s : Ω → Fin d → ℝ) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω, p ω = 1) (C : α → (Fin d → ℝ) → ℝ) :
    let mean := ∑ ω, p ω • s ω
    let expected := fun x ↦ ∑ ω, p ω * C x (s ω)
    let wsMin := ∑ ω, p ω * X.inf' hX (fun x ↦ C x (s ω))
    let hnMin := X.inf' hX expected
    let wsMax := ∑ ω, p ω * X.sup' hX (fun x ↦ C x (s ω))
    let hnMax := X.sup' hX expected
    (wsMin ≤ hnMin ∧ (∀ x ∈ X, hnMin ≤ expected x) ∧ 0 ≤ hnMin - wsMin ∧
      (∀ x ∈ X, (∀ y ∈ X, C x mean ≤ C y mean) → 0 ≤ expected x - hnMin)) ∧
    (hnMax ≤ wsMax ∧ (∀ x ∈ X, expected x ≤ hnMax) ∧ 0 ≤ wsMax - hnMax ∧
      (∀ x ∈ X, (∀ y ∈ X, C y mean ≤ C x mean) → 0 ≤ hnMax - expected x)) := by
  intro mean expected wsMin hnMin wsMax hnMax
  have hMin : wsMin ≤ hnMin := by
    apply Finset.le_inf'
    intro x hx
    exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun y ↦ C y (s ω)) hx) (hp ω)
  have hMax : hnMax ≤ wsMax := by
    apply Finset.sup'_le
    intro x hx
    exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun y ↦ C y (s ω)) hx) (hp ω)
  have hFixedMin : ∀ x ∈ X, hnMin ≤ expected x := fun _ hx ↦ Finset.inf'_le expected hx
  have hFixedMax : ∀ x ∈ X, expected x ≤ hnMax := fun _ hx ↦ Finset.le_sup' expected hx
  exact ⟨⟨hMin, hFixedMin, sub_nonneg.mpr hMin, fun x hx _ ↦ sub_nonneg.mpr (hFixedMin x hx)⟩,
    ⟨hMax, hFixedMax, sub_nonneg.mpr hMax, fun x hx _ ↦ sub_nonneg.mpr (hFixedMax x hx)⟩⟩

end MathlibExt.Probability.Decision.ValueOfInformation
