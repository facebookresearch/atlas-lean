/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.ExponentialUtilityClosedConstraints
import Mathlib.LinearAlgebra.Matrix.Notation

open ExponentialUtility ExponentialUtility.BrownianMarket MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal

-- A bond-only market on a one-point probability space, with the positive horizon T = 1.
private def cashMarket : BrownianMarket (Measure.dirac PUnit.unit)
    (Filtration.const ℝ≥0 ⊥ bot_le) 1 0 0 where
  isProbability := inferInstance
  dimension_le := le_rfl
  W j := Fin.elim0 j
  brownian j := Fin.elim0 j
  indepCoordinates := iIndepFun.of_subsingleton
  adapted j := Fin.elim0 j
  indepIncrements j := Fin.elim0 j
  completedNatural := by
    intro t ht
    change ⊥ = _
    apply le_antisymm bot_le
    intro s _
    by_cases hs : PUnit.unit ∈ s
    · have h : s = Set.univ := Set.eq_univ_of_forall fun ω => by cases ω; exact hs
      rw [h]
      exact @MeasurableSet.univ PUnit ⊥
    · have h : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω => by cases ω; exact hs
      rw [h]
      exact @MeasurableSet.empty PUnit ⊥
  drift := 0
  volatility := 0
  drift_predictable := stronglyMeasurable_const
  volatility_predictable := stronglyMeasurable_const
  drift_bounded := ⟨0, by simp⟩
  volatility_bounded := ⟨0, Filter.Eventually.of_forall fun _ _ _ i => Fin.elim0 i⟩
  elliptic := ⟨1, 2, by norm_num, by norm_num, by simp [dotProduct]⟩
  stockPrice := 0
  stock_adapted := fun _ => measurable_const
  stock_continuous := Filter.Eventually.of_forall fun _ => continuousOn_const
  stock_initial := Filter.Eventually.of_forall fun _ i => Fin.elim0 i
  stock_dynamics := fun _ _ i => Fin.elim0 i

-- Cash starts with capital x and satisfies the stopping-time requirement for every risk aversion.
example (x α : ℝ) : IsAdmissible cashMarket ⟨{0}, isClosed_singleton⟩ x α 0
    (fun _ _ => x) := by
  refine ⟨stronglyMeasurable_const, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z => ⟨0, by simp, by simp⟩
  · exact Filter.Eventually.of_forall fun _ => continuousOn_const
  · simp [dotProduct]
  · simp [dotProduct]
  · intro τ
    change AEMeasurable (fun _ : PUnit => Real.exp (-α * x)) (Measure.dirac PUnit.unit)
    exact aemeasurable_const
  · exact uniformIntegrable_const le_rfl (by simp)
      (memLp_const (μ := Measure.dirac PUnit.unit) (Real.exp (-α * x)))

-- Rectangular volatility: (σ σᵀ) is [5], so the exposure is (2, 4), not the stock drift (10).
example : marketPriceOfRisk (!![1, 2] : Matrix (Fin 1) (Fin 2) ℝ) (fun _ => 10) = ![2, 4] := by
  let σ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
  have h : (σ * σᵀ)⁻¹ = !![1 / 5] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.one_apply_eq]
    change (1 * 1 + 2 * 2 : ℝ) * (1 / 5) = 1
    norm_num
  unfold marketPriceOfRisk
  change σᵀ *ᵥ ((σ * σᵀ)⁻¹ *ᵥ (fun _ => 10)) = _
  rw [h]
  ext i
  fin_cases i <;> norm_num [σ, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

-- With deterministic net wealth 2 and α = 1, the sign and scale match negative exponential utility.
example : expectedUtility (Measure.dirac (0 : ℝ)) 1 (fun _ => 2) =
    ((-Real.exp (-2)) : ℝ) := by
  simp [expectedUtility, max_eq_left (Real.exp_nonneg _)]

-- The extended integral must not fall back to zero on an infinite exponential loss.
example : expectedUtility (volume : Measure ℝ) 1 (fun _ => 0) = ⊥ := by
  simp [expectedUtility]

example (p : EuclideanSpace ℝ (Fin 2)) : nearestPoints {p} p = {p} := by
  ext q
  simp [nearestPoints]
  exact Eq.symm
