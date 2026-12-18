/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Tests for the Cahn–Hilliard–nutrient tumour model: a model satisfying the source's
Assumption 1, the values of its interpolation at the two phases, and the nonnegativity of its
energy. -/

open Set

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardNutrientDirichlet

open Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- A model with unit constants, no chemotaxis or active transport, constant mobility, the
piecewise-linear interpolation `h(y) = max 0 (min 1 ((y+1)/2))` and the quadratic potential
`Ψ(y) = y²/2`. -/
noncomputable def testModel : Model where
  ε := 1
  γ := 1
  χ := 0
  η := 0
  κ := 1
  lamP := 1
  lamA := 1
  lamC := 1
  D := fun _ => 1
  h := fun y => max 0 (min 1 ((y + 1) / 2))
  Ψ := fun y => y ^ 2 / 2
  Ψ' := fun y => y

/-- The test model satisfies the source's Assumption 1, with `D₀ = D₁ = 1`, `h_∞ = 1`,
`s = 2` and `k₁ = 2`. -/
theorem assumptions_testModel : Assumptions testModel := by
  refine ⟨by norm_num [testModel], by norm_num [testModel], by norm_num [testModel], ?_, ?_,
    ?_, ?_, ?_⟩
  · exact ⟨continuous_const, 1, 1, by norm_num, fun y => by norm_num [testModel]⟩
  · refine ⟨?_, ⟨1, fun y => ?_⟩, by norm_num [testModel], by norm_num [testModel]⟩
    · exact continuous_const.max (continuous_const.min (by fun_prop))
    · constructor
      · exact le_max_left _ _
      · simp only [testModel]
        exact max_le (by norm_num) (min_le_left _ _)
  · refine ⟨fun y => by simp only [testModel]; positivity, fun y => ?_, continuous_id⟩
    simpa [testModel] using (hasDerivAt_pow 2 y).div_const 2
  · refine ⟨testModel.Ψ, 0, 0, 0, fun y => by simp, ?_, fun y => ?_, fun y => ?_, 0,
      fun y => by simp⟩
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [testModel, smul_eq_mul]
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
    · exact hasDerivAt_const y (0 : ℝ)
    · exact hasDerivAt_const y (0 : ℝ)
  · refine ⟨2, 2, by norm_num, by norm_num, by norm_num, fun y => ?_⟩
    simp only [testModel]
    rw [show |y| ^ (2 : ℝ) = y ^ 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]]
    nlinarith [sq_nonneg y]

/-- The interpolation takes the value `0` in the healthy phase and `1` in the tumour phase. -/
theorem interpolation_values : testModel.h (-1) = 0 ∧ testModel.h 1 = 1 := by
  constructor <;> norm_num [testModel]

/-- The interpolation stays in `[0, 1]`. -/
theorem interpolation_mem : ∀ y : ℝ, testModel.h y ∈ Icc (0 : ℝ) 1 := by
  intro y
  constructor
  · exact le_max_left _ _
  · simp only [testModel]
    exact max_le (by norm_num) (min_le_left _ _)

/-- The energy of the test model is nonnegative. -/
theorem energy_nonneg_testModel (Ω : Set (E 3)) (φ σ : E 3 → ℝ) (g : Fin 3 → E 3 → ℝ) :
    0 ≤ energy testModel Ω φ σ g :=
  energy_nonneg assumptions_testModel Ω φ σ g

end DomainsTest.Biology.CancerGenomics.CahnHilliardNutrientDirichlet
