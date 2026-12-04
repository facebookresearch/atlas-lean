/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
public import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes
import Mathlib.Tactic.NormNum

public section

/-! # Efficiency and truthfulness do not imply budget balance

For two agents with unrestricted real reports on whether to build a public project, choose to
build exactly when its reported welfare is strictly greater than that of not building. The rule
maximizes welfare even on ties, and with Clarke payments it is dominant-strategy truthful. At
build values `2` and `-1` and no-build values `0`, it builds and charges `1` and `0`. The total
payment is nonzero, and the first agent strictly prefers the other agent's payment for the same
public outcome.

## References

* ATLAS, "Efficiency and truthfulness do not imply budget balance", opening example.
* Noam Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  *Algorithmic Game Theory*, Cambridge University Press, 2007, Theorem 9.17 and Definition 9.19
  (the VCG truthfulness theorem and Clarke pivot rule used in the example).
-/

namespace MathlibExt.GameTheory.MechanismDesign.VCG

/-- **Efficiency and truthfulness do not imply budget balance.** There exists a choice rule `f`
for two agents with arbitrary real reports on `false` (do not build) and `true` (build). It
maximizes welfare at every report profile, and with Clarke pivot payments `p` it is
incentive compatible in dominant strategies. At the profile `v` with no-build values zero and
build values `2` for agent `0` and `-1` for agent `1`, welfare is `0` without the project and `1`
with it, so the rule builds. The payments are `1` and `0`, hence the total collected is `1`, not
zero. Agent `0` strictly prefers paying agent `1`'s payment to paying its own, valuing the same
public outcome with its own valuation in both cases. This is the opening example of the ATLAS
page "Efficiency and truthfulness do not imply budget balance". -/
theorem exists_clarke_public_project_counterexample :
    ∃ f : (Fin 2 → Bool → ℝ) → Bool,
      let v : Fin 2 → Bool → ℝ := fun i a => if a then (if i = 0 then 2 else -1) else 0
      let p := grovesPayment f clarkePivot
      (∀ w a, welfare w a ≤ welfare w (f w)) ∧
        IsIncentiveCompatible f p ∧ welfare v false = 0 ∧ welfare v true = 1 ∧ f v = true ∧
        p v 0 = 1 ∧ p v 1 = 0 ∧ (∑ i, p v i) = 1 ∧ v 0 (f v) - p v 0 < v 0 (f v) - p v 1 := by
  let f (w : Fin 2 → Bool → ℝ) : Bool := if welfare w false < welfare w true then true else false
  let v : Fin 2 → Bool → ℝ := fun i a => if a then (if i = 0 then 2 else -1) else 0
  have heff (w : Fin 2 → Bool → ℝ) (a : Bool) : welfare w a ≤ welfare w (f w) := by
    by_cases h : welfare w false < welfare w true
    · simp only [f, ite_eq_left h]
      cases a
      · exact h.le
      · exact le_rfl
    · simp only [f, ite_eq_right h]
      cases a
      · exact le_rfl
      · exact le_of_not_gt h
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hfalse : welfare v false = 0 := by norm_num [welfare_fin_two, v]
  have htrue : welfare v true = 1 := by norm_num [welfare_fin_two, v, hne]
  have hbuild : f v = true := by norm_num [f, hfalse, htrue]
  have hp₀ : grovesPayment f clarkePivot v 0 = 1 := by
    norm_num [grovesPayment_clarke_bool, hbuild, hfalse, htrue, v]
  have hp₁ : grovesPayment f clarkePivot v 1 = 0 := by
    norm_num [grovesPayment_clarke_bool, hbuild, hfalse, htrue, v, hne]
  refine ⟨f, heff, isIncentiveCompatible_clarke heff, hfalse, htrue, hbuild, hp₀, hp₁, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hp₀, hp₁, add_zero]
  · norm_num [hbuild, hp₀, hp₁, v]

end MathlibExt.GameTheory.MechanismDesign.VCG
