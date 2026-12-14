/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InteractiveFixedEffects
import Mathlib.Data.Fin.VecNotation
/-! Tests for panel data models with interactive fixed effects. -/

namespace Domains.Economics.InteractiveFixedEffects.Tests

open MeasureTheory ProbabilityTheory Filter Topology Matrix

-- Additive effects are the special case `F_t = (1, ξ_t)'` and `λ_i = (α_i, 1)'`.
example (α ξ : ℝ) : ![α, 1] ⬝ᵥ ![1, ξ] = α + ξ := by
  simp [dotProduct, Fin.sum_univ_two]

-- Stacking over periods: `Y_i = X_i β + F λ_i + ε_i`.
example {p r : ℕ} {Ω : Type*} (β : Fin p → ℝ) (X : ℕ → ℕ → Ω → Fin p → ℝ)
    (F : ℕ → Ω → Fin r → ℝ) (L : ℕ → Ω → Fin r → ℝ) (ε : ℕ → ℕ → Ω → ℝ) (Y : ℕ → ℕ → Ω → ℝ)
    (hY : ∀ i t ω, Y i t ω = X i t ω ⬝ᵥ β + L i ω ⬝ᵥ F t ω + ε i t ω) (T i : ℕ) (ω : Ω) :
    (fun t : Fin T => Y i t ω) = regressorMatrix X T i ω *ᵥ β +
      (Matrix.of fun (t : Fin T) j => F t ω j) *ᵥ L i ω + fun t : Fin T => ε i t ω := by
  funext t
  simp only [hY, Pi.add_apply, mulVec, regressorMatrix, Matrix.of_apply, dotProduct_comm (L i ω)]

-- The sum of squared residuals vanishes at an exact fit.
example {p r N T : ℕ} (X : Fin N → Fin T → Fin p → ℝ) (β : Fin p → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) (Λ : Matrix (Fin N) (Fin r) ℝ) :
    sumSquaredResiduals (fun i t => X i t ⬝ᵥ β + F t ⬝ᵥ Λ i) X β F Λ = 0 := by
  simp [sumSquaredResiduals]

-- A constant factor normalizes, and its annihilator subtracts the time mean.
example {T : ℕ} (hT : 0 < T) (Λ : Matrix (Fin 3) (Fin 1) ℝ) :
    IsNormalized (Matrix.of fun (_ : Fin T) (_ : Fin 1) => (1 : ℝ)) Λ ∧
      ∀ v : Fin T → ℝ, annihilator (Matrix.of fun (_ : Fin T) (_ : Fin 1) => (1 : ℝ)) *ᵥ v =
        fun t => v t - (1 / (T : ℝ)) * ∑ s, v s := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ⟨⟨?_, ?_⟩, fun v => ?_⟩
  · ext j k
    fin_cases j; fin_cases k
    simp [Matrix.mul_apply, hT']
  · intro j k h
    fin_cases j; fin_cases k
    exact absurd rfl h
  · funext t
    simp [annihilator, Matrix.mulVec, dotProduct, Matrix.mul_apply, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Matrix.one_apply]

-- `M_F` annihilates the factors: `M_F F = 0` when `F'F/T = I_r`.
example {T r : ℕ} (F : Matrix (Fin T) (Fin r) ℝ) (hF : (1 / (T : ℝ)) • (Fᵀ * F) = 1) :
    annihilator F * F = 0 := by
  rw [annihilator, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.mul_smul, hF, Matrix.mul_one, sub_self]

-- With vanishing loadings the weights `a_ik` vanish and `D(F)` is the first term.
example {p r N T : ℕ} (X : Fin N → Matrix (Fin T) (Fin p) ℝ) (F : Matrix (Fin T) (Fin r) ℝ) :
    identificationMatrix X 0 F = (1 / ((N : ℝ) * T)) • ∑ i, (X i)ᵀ * annihilator F * X i := by
  simp [identificationMatrix]

-- The assumptions are consistent: with no regressors and no factors, zero errors and the
-- outcomes `Y = 0` satisfy the model and Assumptions A–D for `M = 0`.
example : IsInteractiveEffectsPanel (Measure.dirac ()) 0 (Fin.elim0 : Fin 0 → ℝ)
    (fun _ _ _ => Fin.elim0) (fun _ _ => (Fin.elim0 : Fin 0 → ℝ)) (fun _ _ => Fin.elim0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨inferInstance, fun _ _ => measurable_const, fun _ => measurable_const,
    fun _ => measurable_const, fun _ _ => measurable_const, fun _ _ _ => by simp,
    ⟨fun _ _ => by simp, 1, one_pos, ?_⟩, ⟨fun _ => by simp, ⟨0, ?_, fun j => Fin.elim0 j⟩,
      fun _ => by simp, ⟨0, ?_, fun j => Fin.elim0 j⟩⟩,
    ⟨fun _ _ => by simp, ⟨0, 0, fun _ _ _ _ => by simp, fun N T => by simp⟩, ⟨0, by simp⟩,
      fun _ _ _ => by simp, fun N T => by simp⟩,
    fun _ _ _ _ => ⟨indepFun_const_left _ _, indepFun_const_left _ _,
      indepFun_const_left _ _⟩⟩
  · simp only [show ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M.PosSemidef from fun M => by
      rw [Subsingleton.elim M 0]; exact Matrix.PosSemidef.zero]
    simp
  · exact ⟨by simp [Matrix.IsHermitian], fun x hx => absurd (Subsingleton.elim x 0) hx⟩
  · exact ⟨by simp [Matrix.IsHermitian], fun x hx => absurd (Subsingleton.elim x 0) hx⟩

end Domains.Economics.InteractiveFixedEffects.Tests
