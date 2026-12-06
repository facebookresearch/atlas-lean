/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TwoGroupSIRContactThreshold
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the school-contact threshold of a two-group SIR outbreak

Concrete values of `sirField` and `reproductionMatrix`, an explicit solution of the linearized
system, and witnesses that the clauses of `school_contact_threshold` apply: with
`a₁₂ = a₂₁ = 1` and `a₂₂ = 2`, the dominant eigenvalue at `a₁₁ = 2` is `3`, the slope there is
`1/2`, the slope is point-symmetric about `a₂₂`, the ratio bound holds for `α = 1` with the slope
values computed from its formula, and the deviation clause applies to `a₁₁ = 1` and `a₁₁ = 3`, on
either side of `a₂₂ = 2`.
-/

open Filter Set
open scoped Topology Matrix

namespace DomainsTest.Biology.Epidemiology.TwoGroupSIRContactThreshold

open Domains.Biology.Epidemiology.TwoGroupSIRContactThreshold
open MathlibExt.Biology.Dynamics.TuringBranches (leadingEigenvalue)

/-- The two-group SIR field at `S = (1, 1)`, `I = (1, 0)`, `R = 0` with `β = !![2, 1; 1, 3]`. -/
example : sirField !![2, 1; 1, 3] (![1, 1], ![1, 0], 0) = (![-2, -1], ![1, 1], ![1, 0]) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;>
    norm_num [sirField, Fin.sum_univ_two]

/-- The reproduction matrix scales row `i` of `β` by `S_i(0)`. -/
example : reproductionMatrix !![2, 1; 1, 3] ![1 / 2, 1 / 4] = !![1, 1 / 2; 1 / 4, 3 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reproductionMatrix]

/-- `e^{2t} (1, 1)` solves the linearized system for `A = !![2, 1; 1, 2]`, whose eigenvalue
`3` has eigenvector `(1, 1)`. -/
example : IsLinearizedSolution !![2, 1; 1, 2] ![1, 1] fun t => Real.exp (2 * t) • ![1, 1] := by
  refine ⟨by simp, fun t _ => ?_⟩
  have h := (((hasDerivAt_id t).const_mul 2).exp).smul_const (![1, 1] : Fin 2 → ℝ)
  refine (h.congr_deriv ?_).hasDerivWithinAt
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- With `a₁₂ = a₂₁ = 1` and `a₂₂ = 2`, the formula gives `λmax(2) = 3`, the larger eigenvalue
of `!![2, 1; 1, 2]`, whose eigenvalues are `3` and `1`. -/
example : leadingEigenvalue !![2, 1; 1, 2] = 3 ∧
    spectrum ℂ ((!![(2 : ℝ), 1; 1, 2]).map (algebraMap ℝ ℂ)) = {3, 1} := by
  obtain ⟨-, -, h3, -⟩ := school_contact_threshold (a₁₂ := 1) (a₂₁ := 1) (a₂₂ := 2)
    one_pos one_pos two_pos
  obtain ⟨hspec, -, hformula, -⟩ := h3 2
  have h : leadingEigenvalue !![2, 1; 1, 2] = 3 := by
    simp only at hformula
    rw [hformula]
    norm_num
  refine ⟨h, ?_⟩
  simp only at hspec
  rw [hspec, h]
  norm_num

/-- With `a₁₂ = a₂₁ = 1` and `a₂₂ = 2`, the slope of `λmax` is `1/2` at the inflection point
`a₁₁ = a₂₂ = 2`, and it is `1/2 + 1/(2√5)` at `a₁₁ = 3`. -/
example : deriv (fun a₁₁ => leadingEigenvalue !![a₁₁, 1; 1, 2]) 2 = 1 / 2 ∧
    deriv (fun a₁₁ => leadingEigenvalue !![a₁₁, 1; 1, 2]) 3 = 1 / 2 + 1 / (2 * √5) := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := school_contact_threshold (a₁₂ := 1) (a₂₁ := 1) (a₂₂ := 2)
    one_pos one_pos two_pos
  refine ⟨?_, ?_⟩
  · rw [(h6 2).deriv]
    norm_num
  · rw [(h6 3).deriv]
    norm_num

/-- The slope is point-symmetric about `a₂₂`: with `a₁₂ = a₂₁ = 1` and `a₂₂ = 2`, its values at
`a₁₁ = 3` and `a₁₁ = 1` add up to `1`, so its value `1/2 + 1/(2√5)` at `3` gives the value
`1/2 - 1/(2√5)` at `1`, which the slope formula also gives. -/
example : deriv (fun a₁₁ => leadingEigenvalue !![a₁₁, 1; 1, 2]) 1 = 1 / 2 - 1 / (2 * √5) := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, -, -, -, h13, -⟩ :=
    school_contact_threshold (a₁₂ := 1) (a₂₁ := 1) (a₂₂ := 2) one_pos one_pos two_pos
  simp only at h6 h13
  have h := h13 1
  have e : (3 - 2 : ℝ) / (2 * √((3 - 2) ^ 2 + 4 * 1 * 1)) = 1 / (2 * √5) := by norm_num
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, (h6 3).deriv, e] at h
  linarith

/-- With `a₁₂ = a₂₁ = 1` and `a₂₂ = 2` (so `c = 1`), the first ratio bound for `α = 1 < a₂₂ / c`,
with the slope values `1/2 ± 1/(2√5)` at `a₁₁ = 3, 1` and `1/2 - 1/√8` at `a₁₁ = 0` computed
from the slope formula. -/
example : 2 / (√5 - 1) ≤ (1 / √5) / (1 / √8 - 1 / (2 * √5)) := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, -, -, -, -, -, -, -, h17, -⟩ :=
    school_contact_threshold (a₁₂ := 1) (a₂₁ := 1) (a₂₂ := 2) one_pos one_pos two_pos
  simp only at h6 h17
  have hd : ∀ x, deriv (fun a₁₁ => leadingEigenvalue !![a₁₁, 1; 1, 2]) x =
      1 / 2 + (x - 2) / (2 * √((x - 2) ^ 2 + 4 * 1 * 1)) := fun x => (h6 x).deriv
  have hd3 : deriv (fun a₁₁ => leadingEigenvalue !![a₁₁, 1; 1, 2]) (2 + 1) =
      1 / 2 + 1 / (2 * √5) := by
    rw [hd]
    norm_num
  have hd1 : deriv (fun a₁₁ => leadingEigenvalue !![a₁₁, 1; 1, 2]) (2 - 1) =
      1 / 2 - 1 / (2 * √5) := by
    rw [hd]
    norm_num
    ring
  have hd0 : deriv (fun a₁₁ => leadingEigenvalue !![a₁₁, 1; 1, 2]) 0 = 1 / 2 - 1 / √8 := by
    rw [hd]
    norm_num
    ring
  have hα := (h17 1 one_pos (by norm_num)).2.2.1
  simp only [Real.sqrt_one, mul_one] at hα
  rw [hd3, hd1, hd0] at hα
  calc 2 / (√5 - 1) = 2 / (√(4 + 1 ^ 2) - 1) := by norm_num
    _ ≤ _ := hα
    _ = (1 / √5) / (1 / √8 - 1 / (2 * √5)) := by ring

/-- The deviation clause is not vacuous: with `a₁₂ = a₂₁ = 1`, `a₂₂ = 2` and `I(0) = (1, 0)`,
the linearized systems for `a₁₁ = 0`, `1` and `3` have solutions, and for every `k > 0` the
deviation caused by raising `a₁₁` from `0` to `3` eventually exceeds `k` times the one caused
by raising it to `1`. -/
example (k : ℝ) (hk : 0 < k) : ∃ J₀ J₁ J₂ : ℝ → Fin 2 → ℝ,
    IsLinearizedSolution !![0, 1; 1, 2] ![1, 0] J₀ ∧
    IsLinearizedSolution !![1, 1; 1, 2] ![1, 0] J₁ ∧
    IsLinearizedSolution !![3, 1; 1, 2] ![1, 0] J₂ ∧
    ∀ᶠ t in atTop, ∀ i, k * |J₁ t i - J₀ t i| < |J₂ t i - J₀ t i| := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h18⟩ :=
    school_contact_threshold (a₁₂ := 1) (a₂₁ := 1) (a₂₂ := 2) one_pos one_pos two_pos
  have h0 : (0 : Fin 2 → ℝ) ≤ ![1, 0] := by
    intro i
    fin_cases i <;> simp
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    simpa using congrFun h 0
  obtain ⟨W₀, V₀, -, -, -, -, hJ₀, -⟩ := (h3 0).2.2.2 ![1, 0]
  obtain ⟨W₁, V₁, -, -, -, -, hJ₁, -⟩ := (h3 1).2.2.2 ![1, 0]
  obtain ⟨W₂, V₂, -, -, -, -, hJ₂, -⟩ := (h3 3).2.2.2 ![1, 0]
  exact ⟨_, _, _, hJ₀, hJ₁, hJ₂, (h18 1 3 zero_le_one (by norm_num) ![1, 0] h0 hne _ _ _ hJ₀
    hJ₁ hJ₂ k hk).mono fun t ht => ht.1⟩

end DomainsTest.Biology.Epidemiology.TwoGroupSIRContactThreshold
