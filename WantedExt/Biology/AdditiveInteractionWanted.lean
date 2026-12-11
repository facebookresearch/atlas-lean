/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.RiskEffectCollapsibility
import Mathlib.Algebra.Group.Basic

@[expose] public section

namespace WantedExt.Biology.AdditiveInteractionWanted

open WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted

/-- Joint laws of binary marker `G`, response `Y`, and exposure `E`, with mass function
`p g y e` and positive marker–exposure cell masses. -/
def AdmissibleLaw :=
  {p : Bool → Bool → Bool → ℝ //
    (∀ g y e, 0 ≤ p g y e) ∧ (∑ g, ∑ y, ∑ e, p g y e = 1) ∧
      (∀ g e, 0 < massXZ p g e)}

/-- The observed additive interaction contrast `d₁ - d₀` of a law with positive marker–exposure
cells, where
`d_g = P(Y = 1 | G = g, E = 1) - P(Y = 1 | G = g, E = 0)`.
The marker index comes first; `false` and `true` encode zero and one.

Source: VanderWeele and Knol (2014), *A Tutorial on Interaction*, §1.2, equations (1)–(2). -/
noncomputable def additiveInteraction (p : AdmissibleLaw) : ℝ :=
  (stratumRisk p.val true true - stratumRisk p.val true false) -
    (stratumRisk p.val false true - stratumRisk p.val false false)

/-- For an admissible law `p`, `additiveInteraction p = r₁₁ - r₁₀ - r₀₁ + r₀₀`, where
`r_ge = P(Y = 1 | G = g, E = e)` has the marker index first. -/
theorem additiveInteraction_eq_fourRisks (p : AdmissibleLaw) :
    additiveInteraction p =
      stratumRisk p.val true true - stratumRisk p.val true false -
        stratumRisk p.val false true + stratumRisk p.val false false := by
  simp only [additiveInteraction, sub_sub_eq_add_sub, sub_add_eq_add_sub]

end WantedExt.Biology.AdditiveInteractionWanted
