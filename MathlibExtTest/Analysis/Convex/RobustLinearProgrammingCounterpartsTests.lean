/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.RobustLinearProgrammingCounterparts
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for robust counterparts

Check the exact maxima and boundary thresholds by direct calculation. The projected interval
also checks cancellation of the auxiliary variable in the certificate and rejection of a bound
that would be accepted if that cancellation were omitted.
-/

open scoped BigOperators Matrix
open MathlibExt.Analysis.Convex.RobustLinearProgramming

private def loss (s : Bool) : ℝ := if s then 3 else -2

-- One scenario violates a threshold of two; the maximum is three, not the lower value.
example : (Finset.univ : Finset Bool).sup' ⟨true, Finset.mem_univ _⟩ loss = 3 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro s _
    cases s <;> norm_num [loss]
  · exact Finset.le_sup' (s := Finset.univ) loss (Finset.mem_univ true)

-- A singleton need not have a nonnegative worst-case loss.
example : ({false} : Finset Bool).sup' ⟨false, by simp⟩ loss = -2 := by
  simp [loss]

private def boxRadii : Fin 3 → ℝ := ![1, 2, 0]
private def boxCoeffs : Fin 3 → Fin 1 → ℝ := ![![1], ![-2], ![7]]

-- The coefficients of ζ₀ and ζ₁ have opposite signs; ζ₂ is pinned to zero despite its coefficient.
example : IsGreatest
    {v : ℝ | ∃ ζ ∈ Set.Icc (-boxRadii) boxRadii,
      (![1] + ∑ i, ζ i • boxCoeffs i) ⬝ᵥ ![2] = v} 12 := by
  constructor
  · refine ⟨![1, -2, 0], ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [boxRadii]
    · intro i
      fin_cases i <;> norm_num [boxRadii]
    · norm_num [boxCoeffs, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
  · rintro v ⟨ζ, hζ, rfl⟩
    have h₀ : ζ 0 ≤ 1 := by simpa [boxRadii] using hζ.2 (0 : Fin 3)
    have h₁ : -2 ≤ ζ 1 := by simpa [boxRadii] using hζ.1 (1 : Fin 3)
    have h₂ : ζ 2 = 0 := le_antisymm
      (by simpa [boxRadii] using hζ.2 (2 : Fin 3))
      (by simpa [boxRadii] using hζ.1 (2 : Fin 3))
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    norm_num [boxCoeffs, dotProduct, Fin.sum_univ_succ, h₂]
    linarith

-- With no uncertain coordinates the affine expression is just its nominal value.
example (ζ : Fin 0 → ℝ) :
    (![3] + ∑ i, ζ i • (fun j : Fin 0 => j.elim0 : Fin 0 → Fin 1 → ℝ) i) ⬝ᵥ ![2] = 6 := by
  norm_num [dotProduct, Fin.sum_univ_succ]

-- The lifted inequalities are u ≥ 2, ζ + 1 ≥ u, ζ ≤ 3, so ζ ranges over [1,3].
private def P : Matrix (Fin 3) (Fin 1) ℝ := ![![0], ![1], ![-1]]
private def Q : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![-1], ![0]]
private def p : Fin 3 → ℝ := ![-2, 1, 3]

private theorem interval_projection (ζ : Fin 1 → ℝ) :
    (∃ u, 0 ≤ P *ᵥ ζ + Q *ᵥ u + p) ↔ ζ 0 ∈ Set.Icc (1 : ℝ) 3 := by
  constructor
  · rintro ⟨u, h⟩
    have h₀ := h (0 : Fin 3)
    have h₁ := h (1 : Fin 3)
    have h₂ := h (2 : Fin 3)
    change 0 ≤ (P *ᵥ ζ + Q *ᵥ u + p) 0 at h₀
    change 0 ≤ (P *ᵥ ζ + Q *ᵥ u + p) 1 at h₁
    change 0 ≤ (P *ᵥ ζ + Q *ᵥ u + p) 2 at h₂
    norm_num [P, Q, p, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨![2], fun j => ?_⟩
    change 0 ≤ (P *ᵥ ζ + Q *ᵥ ![2] + p) j
    fin_cases j <;> norm_num [P, Q, p, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      linarith

private theorem affine_gap (ζ : Fin 1 → ℝ) (t : ℝ) :
    ((![3] + ∑ i, ζ i • (![![1]] : Fin 1 → Fin 1 → ℝ) i) ⬝ᵥ ![1] ≤ t + ζ ⬝ᵥ ![3]) ↔
      3 - 2 * ζ 0 ≤ t := by
  simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  norm_num [dotProduct, Fin.sum_univ_succ]
  constructor <;> intro h <;> linarith

-- Because the coefficient of ζ in the gap is -2, the lower endpoint saturates the bound 1.
example : IsGreatest {v : ℝ | ∃ ζ : Fin 1 → ℝ,
    (∃ u, 0 ≤ P *ᵥ ζ + Q *ᵥ u + p) ∧ 3 - 2 * ζ 0 = v} 1 := by
  constructor
  · refine ⟨![1], (interval_projection _).2 ⟨le_rfl, by norm_num⟩, by norm_num⟩
  · rintro v ⟨ζ, hζ, rfl⟩
    linarith [((interval_projection ζ).1 hζ).1]

-- The concrete certificate uses both rows that contain u, with equal multipliers.
example : ∃ y, 0 ≤ y ∧ p ⬝ᵥ y + (![3] : Fin 1 → ℝ) ⬝ᵥ ![1] ≤ 1 ∧
    Qᵀ *ᵥ y = 0 ∧ ∀ i, (Pᵀ *ᵥ y) i + (![1] : Fin 1 → ℝ) ⬝ᵥ ![1] = (![3] : Fin 1 → ℝ) i := by
  refine ⟨![2, 2, 0], ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ (![2, 2, 0] : Fin 3 → ℝ) i
    fin_cases i <;> norm_num
  · norm_num [p, dotProduct, Fin.sum_univ_succ]
  · funext i
    fin_cases i
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    norm_num [Q, Fin.sum_univ_succ]
  · intro i
    fin_cases i
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    norm_num [P, Fin.sum_univ_succ]

-- With the same projected interval no certificate can claim the stricter bound of zero.
example : ¬ ∃ y, 0 ≤ y ∧ p ⬝ᵥ y + 3 ≤ 0 ∧ Qᵀ *ᵥ y = 0 ∧ (Pᵀ *ᵥ y) 0 = 2 := by
  rintro ⟨y, hy, hp, hQ, hP⟩
  have hQ₀ := congrFun hQ (0 : Fin 1)
  have hy₂ : 0 ≤ y 2 := hy 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct] at hQ₀ hP
  norm_num [P, Q, p, dotProduct, Fin.sum_univ_succ] at hp hQ₀ hP
  linarith

-- A contradictory zero row makes the projection empty, even with free auxiliary variables.
example : ¬ ∃ ζ u : Fin 1 → ℝ,
    0 ≤ (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ζ + (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u + ![-1] := by
  rintro ⟨ζ, u, h⟩
  have hi : (0 : ℝ) ≤ (![(-1 : ℝ)] : Fin 1 → ℝ) 0 := by
    simpa only [Matrix.zero_mulVec, zero_add, Pi.zero_apply] using h (0 : Fin 1)
  norm_num at hi

-- Public finite-case client: a bound on all scenarios is a bound on the maximum.
example : (Finset.univ : Finset Bool).sup' ⟨true, Finset.mem_univ _⟩ loss ≤ 3 := by
  have hU : (Finset.univ : Finset Bool).Nonempty := ⟨true, Finset.mem_univ _⟩
  apply (robust_counterparts.1 Finset.univ hU loss 3).2
  intro s _
  cases s <;> norm_num [loss]

-- Public box-case client: the same hand-computed threshold is certified by the formula.
example (ζ : Fin 3 → ℝ) (hζ : ζ ∈ Set.Icc (-boxRadii) boxRadii) :
    (![1] + ∑ i, ζ i • boxCoeffs i) ⬝ᵥ ![2] ≤ 12 := by
  have hr : 0 ≤ boxRadii := by
    intro i
    fin_cases i <;> norm_num [boxRadii]
  refine (robust_counterparts.{0}.2.2 boxRadii hr ![1] ![2] boxCoeffs 12).2 ?_ ζ hζ
  norm_num [boxRadii, boxCoeffs, dotProduct, Fin.sum_univ_succ]

-- Public API client: recover a certificate from robustness of the original affine row.
example : ∃ y, 0 ≤ y ∧ p ⬝ᵥ y + (![3] : Fin 1 → ℝ) ⬝ᵥ ![1] ≤ 1 ∧ Qᵀ *ᵥ y = 0 ∧
    ∀ i, (Pᵀ *ᵥ y) i + (![![1]] : Fin 1 → Fin 1 → ℝ) i ⬝ᵥ ![1] = (![3] : Fin 1 → ℝ) i := by
  have hne : ∃ ζ u, 0 ≤ P *ᵥ ζ + Q *ᵥ u + p :=
    ⟨![1], (interval_projection ![1]).2 ⟨le_rfl, by norm_num⟩⟩
  apply (robust_counterparts.{0}.2.1 P Q p ![3] ![1] ![![1]] 1 ![3] hne).1
  intro ζ hζ
  apply (affine_gap ζ 1).2
  linarith [((interval_projection ζ).1 hζ).1]
