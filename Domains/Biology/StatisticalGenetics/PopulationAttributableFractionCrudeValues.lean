/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinMiettinen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Computing crude attributable-fraction quantities from stratum masses

The exposed, exposed-case, and unexposed-case masses determine the risks, the crude risk
ratio, the exposure prevalence among cases, and both attributable-fraction calculations.
-/

namespace Domains.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
  (exposurePrevalence levin observedRisk)

/-- **Crude attributable-fraction values from stratum masses.** Given finite strata, write `Pe`
for the exposure prevalence, `A` and `U` for the exposed and unexposed case masses, and `RR`
for `(A / Pe) / (U / (1 - Pe))`. The exposed and unexposed risks are `A / Pe` and `U / (1 - Pe)`,
and the exposure prevalence among cases is `A / (A + U)`. Substituting these values also computes
the two crude attributable-fraction formulas. The equations use Lean's total division. -/
public theorem crude_paf_quantities_eq {𝒵 : Type*} [Fintype 𝒵] (pz e r₀ r₁ : 𝒵 → ℝ) :
    let Pe := ∑ z, pz z * e z
    let A := ∑ z, pz z * e z * r₁ z
    let U := ∑ z, pz z * (1 - e z) * r₀ z
    let RR := (A / Pe) / (U / (1 - Pe))
    let Pc := A / (A + U)
    exposurePrevalence pz e = Pe ∧
      riskExposed pz e r₁ = A / Pe ∧ riskUnexposed pz e r₀ = U / (1 - Pe) ∧
      crudeRR pz e r₀ r₁ = RR ∧ casePrevalence pz e r₀ r₁ = Pc ∧
      levin (exposurePrevalence pz e) (crudeRR pz e r₀ r₁) = Pe * (RR - 1) / (1 + Pe * (RR - 1)) ∧
      miettinen (casePrevalence pz e r₀ r₁) (crudeRR pz e r₀ r₁) = Pc * (RR - 1) / RR := by
  have hObserved : observedRisk pz e r₀ r₁ =
      (∑ z, pz z * e z * r₁ z) + (∑ z, pz z * (1 - e z) * r₀ z) := by
    simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  simp only [hObserved, exposurePrevalence, riskExposed, riskUnexposed, crudeRR, casePrevalence,
    levin, miettinen, eq_self, and_self]

end Domains.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
