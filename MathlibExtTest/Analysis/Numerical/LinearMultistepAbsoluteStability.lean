/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistepAbsoluteStability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Strict-root, singular-step, and real-interval tests for multistep absolute stability. -/

namespace MathlibExt.Analysis.Numerical

open Polynomial LinearMultistepData

private noncomputable def euler (β : Fin 2 → ℝ) : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] β (by norm_num [Fin.last]) (Or.inl (by norm_num))

private theorem euler_rho (β : Fin 2 → ℝ) : (euler β).rho = X - 1 := by
  ext j
  rcases j with _ | _ | j <;> norm_num [euler, coeff_rho, coeff_sub, coeff_X, coeff_one]

private theorem explicit_sigma : (euler ![1, 0]).sigma = 1 := by
  ext j
  rcases j with _ | _ | j <;> norm_num [euler, coeff_sigma, coeff_one]

private theorem backward_sigma : (euler ![0, 1]).sigma = X := by
  ext j
  rcases j with _ | _ | j <;> norm_num [euler, coeff_sigma, coeff_X]

-- At the singular backward Euler parameter the polynomial is a nonzero constant: its root
-- condition alone holds vacuously, but the method cannot determine the newest sample.
example : (∀ z : ℂ, ¬ ((euler ![0, 1]).stabilityPolynomial 1).IsRoot z) ∧
    (1 : ℂ) ∉ (euler ![0, 1]).absoluteStabilityRegion := by
  have hp : (euler ![0, 1]).stabilityPolynomial 1 = -1 := by
    simp [stabilityPolynomial, euler_rho, backward_sigma]
  constructor
  · intro z
    simp [hp, IsRoot]
  · intro hw
    have h := hw.1
    simp [hp] at h

-- An open interval strictly inside the real stability interval qualifies; it need not be maximal.
example : (euler ![1, 0]).IsIntervalOfAbsoluteStability (-1) 0 := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  rw [absoluteStabilityRegion_of_explicitEuler (euler_rho _) explicit_sigma]
  change ‖(1 : ℂ) + x‖ < 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  obtain ⟨hx₁, hx₂⟩ := hx
  constructor <;> linarith

-- A genuinely complex boundary point has root i; strict stability excludes it.
example : (-1 + Complex.I) ∉ (euler ![1, 0]).absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_of_explicitEuler (euler_rho _) explicit_sigma]
  change ¬ ‖(1 : ℂ) + (-1 + Complex.I)‖ < 1
  simp

open Filter Topology in
example {h : ℝ} (hh : 0 < h) (lam : ℂ) :
    (h : ℂ) * lam ∈ (euler ![1, 0]).absoluteStabilityRegion ↔
      ∀ y₀ : ℂ, Tendsto (fun n : ℕ ↦ (1 + (h : ℂ) * lam) ^ n * y₀) atTop (𝓝 0) :=
  explicitEuler_mem_iff_decay (euler_rho _) explicit_sigma hh lam

private theorem twoStep_last : (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by
  norm_num [Fin.last]

private theorem twoStep_first : (![1, 0, 1] : Fin 3 → ℝ) 0 ≠ 0 := by norm_num

private noncomputable def twoStep : LinearMultistepData 2 :=
  linearMultistepMethod 2 (by decide) ![1, 0, 1] ![1, 0, 0] twoStep_last (Or.inl twoStep_first)

-- At w = 1 the recurrence is yₙ₊₂ = 0: the root zero is allowed with multiplicity two.
-- At w = 2 the same method has a root at one, which is excluded.
private theorem twoStep_poly (w : ℂ) : twoStep.stabilityPolynomial w = X ^ 2 + C (1 - w) := by
  ext j
  rw [coeff_stabilityPolynomial, twoStep, coeff_rho, coeff_sigma, coeff_add, coeff_X_pow, coeff_C]
  rcases j with _ | _ | _ | j <;> norm_num

example : (1 : ℂ) ∈ twoStep.absoluteStabilityRegion ∧
    (2 : ℂ) ∉ twoStep.absoluteStabilityRegion := by
  constructor
  · change (_ ∧ _)
    simp [twoStep_poly, IsRoot]
  · intro h
    have hb := h.2 1 (by norm_num [twoStep_poly, IsRoot])
    norm_num at hb

end MathlibExt.Analysis.Numerical
