/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.OneArmRiskBounds

/-!
# Tests for the bounds on one intervention risk without overlap

* The stratum masses of a table sum to `1`.
* With overlap for arm `t` (every stratum receives arm `t` with positive probability), the
  missing arm mass is `0`, and the bounds identify the risk: `P(Y t = 1) = K_t`.
* When arm `t` never occurs, `K_t = 0` and `M_t = 1`, and the bounds are `0 ≤ P(Y t = 1) ≤ 1`.
* A one-stratum table in which every unit is assigned `1` with outcome `1`: for arm `1`,
  `K = 1` and `M = 0`; for arm `0`, `K = 0` and `M = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Causality
open MathlibExt.Probability.Causality.OneArmRiskBounds

namespace MathlibExtTest.Probability.Causality.OneArmRiskBounds

variable {S : Type*} [Fintype S]

/-- The stratum masses of a table sum to `1`. -/
theorem sum_stratumMass (p : PMF ((S × Bool) × Bool)) : ∑ x, stratumMass p x = 1 := by
  have h1 : ∑ z : S × Bool, (p.map Prod.fst) z = 1 := by
    have h := (p.map Prod.fst).tsum_coe
    rwa [tsum_fintype] at h
  have h2 : ∑ z : S × Bool, ((p.map Prod.fst) z).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top _ z), h1, ENNReal.toReal_one]
  rw [← h2, Fintype.sum_prod_type]
  simp [stratumMass, armMass, add_comm]

/-- With overlap for arm `t`, the missing arm mass is `0`. -/
theorem missingArmMass_eq_zero (p : PMF ((S × Bool) × Bool)) {t : Bool}
    (h : ∀ x, 0 < armMass p x t) : missingArmMass p t = 0 := by
  rw [missingArmMass, Finset.filter_false_of_mem fun x _ => (h x).ne', Finset.sum_empty]

/-- With overlap for arm `t`, the bounds identify the risk. -/
theorem measureReal_eq_supportedRiskSum {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S] {p : PMF ((S × Bool) × Bool)}
    {X : Ω → S} {A : Ω → Bool} {Y : Bool → Ω → ℝ} (hX : Measurable X) (hA : Measurable A)
    (t : Bool) (hY : Measurable (Y t))
    (hlaw : HasLaw (fun ω => ((X ω, A ω),
      decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1))) p.toMeasure Q)
    (hCI : CondIndepDiscrete Q {ω | A ω = true} (Y t) X) (h : ∀ x, 0 < armMass p x t) :
    Q.real {ω | Y t ω = 1} = supportedRiskSum p t := by
  obtain ⟨-, -, -, h1, h2⟩ := one_arm_risk_bounds hX hA t hY hlaw hCI
  rw [missingArmMass_eq_zero p h, add_zero] at h2
  exact le_antisymm h2 h1

/-- When arm `t` never occurs, `K_t = 0` and `M_t = 1`. -/
theorem supportedRiskSum_missingArmMass_of_absent (p : PMF ((S × Bool) × Bool)) {t : Bool}
    (h : ∀ x, armMass p x t = 0) : supportedRiskSum p t = 0 ∧ missingArmMass p t = 1 := by
  constructor
  · rw [supportedRiskSum, Finset.filter_false_of_mem fun x _ => by simp [h x],
      Finset.sum_empty]
  · rw [missingArmMass, Finset.filter_true_of_mem fun x _ => h x, ← sum_stratumMass p]

/-- A one-stratum table in which every unit is assigned `1` with outcome `1`. -/
noncomputable def allTreated : PMF ((Unit × Bool) × Bool) :=
  PMF.pure (((), true), true)

theorem armMass_allTreated (x : Unit) (t : Bool) :
    armMass allTreated x t = if t then 1 else 0 := by
  cases t <;> simp [armMass, allTreated, PMF.pure_map]

theorem allTreated_apply (x : Unit) : (allTreated ((x, true), true)).toReal = 1 := by
  simp [allTreated]

/-- For arm `1`, `K = 1` and `M = 0`. -/
theorem allTreated_arm_one :
    supportedRiskSum allTreated true = 1 ∧ missingArmMass allTreated true = 0 := by
  constructor
  · simp [supportedRiskSum, stratumMass, armMass_allTreated, allTreated_apply]
  · simp [missingArmMass, armMass_allTreated]

/-- For arm `0`, `K = 0` and `M = 1`. -/
theorem allTreated_arm_zero :
    supportedRiskSum allTreated false = 0 ∧ missingArmMass allTreated false = 1 := by
  constructor
  · simp [supportedRiskSum, armMass_allTreated]
  · simp [missingArmMass, stratumMass, armMass_allTreated]

#print axioms one_arm_risk_bounds

end MathlibExtTest.Probability.Causality.OneArmRiskBounds
