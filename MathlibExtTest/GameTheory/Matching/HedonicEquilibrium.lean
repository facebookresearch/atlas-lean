/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.HedonicEquilibrium

/-! # Tests for hedonic price equilibria

* The extended distributions of buyer and seller types are probability measures, and so is the
  assignment of a hedonic equilibrium.
* The subtraction of `EReal` has the source's conventions `(-∞) - (-∞) = -∞` and `∞ - ∞ = -∞`.
-/

namespace MathlibExtTest.GameTheory.Matching.HedonicEquilibrium

open MeasureTheory Set
open MathlibExt.GameTheory.HedonicEquilibrium

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [TopologicalSpace.SeparableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [BorelSpace X] [BorelSpace Y] [BorelSpace Z]

-- The extended distribution of buyer types is a probability measure.
example (M : HedonicModel X Y Z) : M.μ univ = 1 := by
  have := M.isFiniteMeasure_μ₀
  have := M.isFiniteMeasure_ν₀
  rw [M.μ_eq, smul_apply, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, ← add_assoc]
  exact ENNReal.inv_mul_cancel (by simp) (by simp [measure_ne_top])

-- The extended distribution of seller types is a probability measure.
example (M : HedonicModel X Y Z) : M.ν univ = 1 := by
  have := M.isFiniteMeasure_μ₀
  have := M.isFiniteMeasure_ν₀
  rw [M.ν_eq, smul_apply, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one,
    show M.ν₀ univ + (M.μ₀ univ + 1) = M.μ₀ univ + M.ν₀ univ + 1 by ring]
  exact ENNReal.inv_mul_cancel (by simp) (by simp [measure_ne_top])

-- The assignment of a hedonic equilibrium has the total mass of the buyer distribution.
example (M : HedonicModel X Y Z) (α : Measure (X × Y × Z)) (P : Z → EReal)
    (h : IsHedonicEquilibrium M α P) : α univ = M.μ univ := by
  rw [← h.2.1, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]

-- The conventions of the source for differences of infinite values.
example : (⊥ : EReal) - ⊥ = ⊥ := EReal.bot_sub _
example : (⊤ : EReal) - ⊤ = ⊥ := EReal.sub_top _

end MathlibExtTest.GameTheory.Matching.HedonicEquilibrium
