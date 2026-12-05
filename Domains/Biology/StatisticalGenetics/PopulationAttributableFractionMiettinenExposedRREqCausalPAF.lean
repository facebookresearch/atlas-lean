/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinMiettinen
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Miettinen's formula under confounding

This module holds the risk ratio standardized to the exposed and the proof that Miettinen's
formula with the exposure prevalence among cases and that risk ratio equals the causal
population attributable fraction in a finite strata model with positive normalized weights,
exposure probabilities strictly between zero and one, and stratum-specific risks in $[0, 1]$,
provided the exposed-weighted baseline risk $\sum_z P(z) e(z) r_0(z)$ and the
exposed-weighted exposed risk $\sum_z P(z) e(z) r_1(z)$ are positive, with no assumption on
confounding.

## References

* O. S. Miettinen, "Proportion of disease caused or prevented by a given exposure,
  trait or intervention", Am. J. Epidemiol. 99 (1974) 325–332.
* exposition in A. Khosravi, M. Nazemipour, T. Shinozaki and M. A. Mansournia,
  "Population attributable fraction in textbooks: Time to revise" (2021), formulas (4) and (5).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction

variable {𝒵 : Type*} [Fintype 𝒵]

/-- The risk ratio standardized to the exposed, `∑_z P(z) e(z) r₁(z) / ∑_z P(z) e(z) r₀(z)`. It is
meaningful when `∑_z P(z) e(z) r₀(z) > 0`; a zero denominator gives `0` by Lean's convention
`x / 0 = 0`. -/
noncomputable def exposedStandardizedRR (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * e z * r₁ z) / ∑ z, pz z * e z * r₀ z

set_option linter.unusedVariables false in
/-- **Miettinen's formula under confounding** (Miettinen 1974; Khosravi et al. 2021). In the finite
strata model, let `P(z) > 0` with `∑_z P(z) = 1`, `0 < e(z) < 1` and `0 ≤ r₀(z), r₁(z) ≤ 1`, and
let `∑_z P(z) e(z) r₀(z) > 0` and `∑_z P(z) e(z) r₁(z) > 0`. With no assumption on confounding,
Miettinen's formula with the exposure prevalence among cases and the risk ratio standardized to
the exposed equals the causal attributable fraction.

Source: Khosravi et al. (2021), on plugging in the risk ratio standardized to the exposed. -/
public theorem miettinen_exposedRR_eq_causalPAF (pz e r₀ r₁ : 𝒵 → ℝ)
    (hpz : ∀ z, 0 < pz z) (hsum : ∑ z, pz z = 1) (he0 : ∀ z, 0 < e z) (he1 : ∀ z, e z < 1)
    (hr₀ : ∀ z, 0 ≤ r₀ z) (hr₀' : ∀ z, r₀ z ≤ 1) (hr₁ : ∀ z, 0 ≤ r₁ z) (hr₁' : ∀ z, r₁ z ≤ 1)
    (h₀ : 0 < ∑ z, pz z * e z * r₀ z) (h₁ : 0 < ∑ z, pz z * e z * r₁ z) :
    miettinen (casePrevalence pz e r₀ r₁) (exposedStandardizedRR pz e r₀ r₁) =
      causalPAF pz e r₀ r₁ := by
  have hB : 0 ≤ ∑ z, pz z * (1 - e z) * r₀ z := by
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (mul_nonneg (le_of_lt (hpz z)) (le_of_lt (sub_pos.mpr (he1 z)))) (hr₀ z)
  have hO : observedRisk pz e r₀ r₁ =
      (∑ z, pz z * e z * r₁ z) + (∑ z, pz z * (1 - e z) * r₀ z) := by
    simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  have hC : (∑ z, pz z * r₀ z) =
      (∑ z, pz z * e z * r₀ z) + (∑ z, pz z * (1 - e z) * r₀ z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hS : 0 < (∑ z, pz z * e z * r₁ z) + ∑ z, pz z * (1 - e z) * r₀ z :=
    add_pos_of_pos_of_nonneg h₁ hB
  unfold miettinen casePrevalence exposedStandardizedRR causalPAF
  rw [hO, hC]
  field_simp [h₀.ne', h₁.ne', hS.ne']
  ring

end WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
