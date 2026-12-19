/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SpectralGrowthHessians
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A diagonal projection has nonzero mixed off-diagonal sensitivity -/

open Matrix
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 1]
private abbrev Z : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1 / 2]
private abbrev e : Fin 2 → ℝ := ![1, 0]

example : ∃ L : Matrix (Fin 2) (Fin 2) ℝ → ℝ, L 0 = 3 ∧
    fderiv ℝ L 0 (Matrix.single 0 0 1) = 1 ∧
    fderiv ℝ (fderiv ℝ L) 0 (Matrix.single 0 1 1) (Matrix.single 1 0 1) = 1 / 2 := by
  have hw : A *ᵥ e = (3 : ℝ) • e := by
    ext i; fin_cases i <;> norm_num [A, e, mulVec, dotProduct, Fin.sum_univ_two]
  have hn : e ⬝ᵥ e = 1 := by norm_num [e, dotProduct, Fin.sum_univ_two]
  have hz : ((3 : ℝ) • 1 - A) * Z = 1 - vecMulVec e e := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Z, e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hv : e ᵥ* Z = 0 := by
    ext i; fin_cases i <;> norm_num [Z, e, vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨L, _, hL, _, _, _, _, first, second⟩ :=
    PopulationGrowth.entry_sensitivities A Z 3 e e hw hn hz hv
  refine ⟨L, hL, ?_, ?_⟩
  · simpa [e] using first 0 0
  · simpa [Z, e] using second 0 1 1 0

-- The positive branch 1 + t of diag(2, 1 + t) fails local dominance even at t = 0.
example : ¬ ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ spectrum ℂ (Matrix.diagonal ![(2 : ℂ), (1 + t : ℝ)]),
    ‖z‖ ≤ 1 + t := by
  intro h
  have h₀ : ∀ z ∈ spectrum ℂ (Matrix.diagonal ![(2 : ℂ), (1 + (0 : ℝ) : ℝ)]),
      ‖z‖ ≤ 1 + (0 : ℝ) := mem_of_mem_nhds h
  have two := h₀ 2 (by rw [spectrum_diagonal]; exact ⟨0, rfl⟩)
  norm_num at two

-- In one stage with unit fertility and zero baseline transition, R₀(u) = 1 / (1 - u).
open scoped Matrix.Norms.Operator in
example : let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R₀ := fun U : Matrix (Fin 1) (Fin 1) ℝ =>
      (spectralRadius ℂ ((F * (1 - U)⁻¹).map (algebraMap ℝ ℂ))).toReal
    fderiv ℝ (fderiv ℝ R₀) 0 (Matrix.single 0 0 1) (Matrix.single 0 0 1) = 2 := by
  have h := PopulationGrowth.single_offspring_reproductive_hessian (n := 0) 1 0
    (by intro i j hi; fin_cases i; exact (hi rfl).elim) (by simp) (by simp)
  refine (h.2 0 0 0 0).trans ?_
  norm_num
