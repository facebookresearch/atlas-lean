/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SyntheticControl

/-!
# Tests for the synthetic control estimator

A deterministic panel with two control units and three periods, the intervention starting in
period `2`: the treatment indicator, the observed outcomes, a pre-intervention average, the
estimator for weights on one control unit, the discrepancy and its minimizers, and the
fixed-effects reading of a factor model with a constant factor.
-/

open MeasureTheory Convexity Matrix

namespace DomainsTest.Economics.SyntheticControl

open Domains.Economics.SyntheticControl

/-- A panel with units `0, 1, 2`, periods `0, 1, 2`, the intervention from period `2` on, the
outcome without the intervention `i + t`, the effect `10` on every unit and the covariate `i`. -/
private noncomputable def testPanel : Panel Unit 2 3 1 where
  T₀ := 2
  T₀_le := by norm_num
  outcomeWith i t _ := (i : ℝ) + t + 10
  outcomeWithout i t _ := (i : ℝ) + t
  covariate i _ _ := i

example : testPanel.treatment 0 2 = 1 := by
  simp [Panel.treatment, testPanel]

example : testPanel.treatment 0 1 = 0 := by
  simp [Panel.treatment, testPanel]

example : testPanel.treatment 1 2 = 0 := by
  simp [Panel.treatment, testPanel]

-- The exposed unit's observed outcome in period `2` is its outcome with the intervention.
example : testPanel.outcome 0 2 () = 12 := by
  rw [testPanel.outcome_zero_of_le (by simp [testPanel]) ()]
  norm_num [testPanel]

-- A control unit's observed outcome is its outcome without the intervention.
example : testPanel.outcome 1 2 () = 3 := by
  rw [testPanel.outcome_of_treatment_eq_zero (by simp [Panel.treatment]) ()]
  norm_num [testPanel]

-- The effect on every unit is `10`.
example (i : Fin 3) (t : Fin 3) : testPanel.effect i t () = 10 := by
  simp [Panel.effect, testPanel]

-- The pre-intervention average of unit `1`: its outcomes `1` and `2` in periods `0` and `1`.
example : testPanel.preCombination (fun _ => 1 / 2) 1 () = 3 / 2 := by
  have h (s : Fin testPanel.T₀) : testPanel.outcome 1 (Fin.castLE testPanel.T₀_le s) () =
      1 + ((Fin.castLE testPanel.T₀_le s : Fin 3) : ℝ) := by
    rw [testPanel.outcome_of_treatment_eq_zero (by simp [Panel.treatment]) ()]
    simp [testPanel]
  simp only [Panel.preCombination, h]
  change ∑ s : Fin 2, 1 / 2 * (1 + ((s : ℕ) : ℝ)) = 3 / 2
  simp [Fin.sum_univ_two]
  norm_num

-- The characteristics of unit `1` start with its covariate.
example : testPanel.characteristics (M := 0) Fin.elim0 1 () (Sum.inl 0) = 1 := by
  simp [Panel.characteristics, testPanel]

-- With all weight on control unit `2`, the estimator in period `2` is `12 - 4 = 8`, and it falls
-- short of the effect `10` by `2`: the estimator minus the effect is the difference `2 - 4` of the
-- outcomes without the intervention.
example : testPanel.estimator (fun _ => StdSimplex.single 1) 2 () = 8 := by
  rw [Panel.estimator, testPanel.outcome_zero_of_le (by simp [testPanel]) ()]
  simp only [Fin.sum_univ_two, StdSimplex.weights_single]
  rw [testPanel.outcome_of_treatment_eq_zero (testPanel.treatment_succ 0 2) (),
    testPanel.outcome_of_treatment_eq_zero (testPanel.treatment_succ 1 2) ()]
  norm_num [testPanel]

example : testPanel.estimator (fun _ => StdSimplex.single 1) 2 () - testPanel.effect 0 2 () =
    2 - 4 := by
  rw [testPanel.estimator_sub_effect _ (by simp [testPanel]) ()]
  simp only [Fin.sum_univ_two, StdSimplex.weights_single]
  norm_num [testPanel]

-- A control unit whose characteristics equal the exposed unit's gives discrepancy `0`, so all
-- weight on it minimizes the discrepancy, for every matrix `V`.
example (V : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSyntheticControlWeights V ![1, 2] !![1, 5; 2, 7] (StdSimplex.single 0) := by
  intro W'
  have h0 : discrepancy V ![1, 2] !![1, 5; 2, 7] (StdSimplex.single 0) = 0 := by
    have : (![1, 2] : Fin 2 → ℝ) -
        !![1, 5; 2, 7] *ᵥ ⇑(StdSimplex.single (R := ℝ) (0 : Fin 2)).weights = 0 := by
      ext c
      fin_cases c <;> simp [dotProduct, Fin.sum_univ_two]
    rw [discrepancy, this]
    simp
  rw [h0]
  exact Real.sqrt_nonneg _

-- For a matrix that is not positive semidefinite the square root is read as `0`.
example : discrepancy !![-1] ![1] !![0] (StdSimplex.single (0 : Fin 1)) = 0 := by
  norm_num [discrepancy, mulVec, dotProduct, Real.sqrt_eq_zero']

-- Synthetic control weights exist for any data with at least one control unit.
example (V : Matrix (Fin 3) (Fin 3) ℝ) (X₁ : Fin 3 → ℝ) (X₀ : Matrix (Fin 3) (Fin 4) ℝ) :
    ∃ W, IsSyntheticControlWeights V X₁ X₀ W :=
  exists_isSyntheticControlWeights V X₁ X₀

example (V : Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) ℝ) :
    ∃ W : Unit → StdSimplex ℝ (Fin 2), ∀ ω, IsSyntheticControlWeights V
      (testPanel.treatedCharacteristics Fin.elim0 ω)
      (testPanel.controlCharacteristics Fin.elim0 ω) (W ω) :=
  testPanel.exists_syntheticControlWeights Fin.elim0 V

/-- The test panel's outcomes without the intervention follow a factor model with common factor
`t`, covariate coefficient `1`, one common factor equal to `1` with loading `0`, and shocks `0`,
under the unit mass at the only outcome. -/
private noncomputable def testFactorModel : testPanel.FactorModel (Measure.dirac ()) 1 where
  commonFactor t _ := t
  coefficient _ _ _ := 1
  factor _ _ _ := 1
  loading _ _ _ := 0
  shock _ _ _ := 0
  outcomeWithout_eq i t ω := by simp [testPanel, add_comm]
  integrable_shock _ _ := integrable_zero _ _ _
  integral_shock _ _ := integral_zero _ _

-- Its common factor does not depend on the period, so it is a fixed-effects model.
example : ∃ (δ : Fin 3 → Unit → ℝ) (θ : Fin 3 → Fin 1 → Unit → ℝ) (η : Fin 3 → Unit → ℝ)
    (ε : Fin 3 → Fin 3 → Unit → ℝ),
    (∀ i t ω, testPanel.outcomeWithout i t ω =
      δ t ω + ∑ l, θ t l ω * testPanel.covariate i l ω + η i ω + ε i t ω) ∧
    (∀ i t, Integrable (ε i t) (Measure.dirac ())) ∧
      ∀ i t, ∫ ω, ε i t ω ∂(Measure.dirac ()) = 0 :=
  (testPanel.exists_factorModel_const_iff (Measure.dirac ())).mp
    ⟨1, testFactorModel, fun _ _ => rfl⟩

end DomainsTest.Economics.SyntheticControl
