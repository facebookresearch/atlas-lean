/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ContinuousTimeOracleSearch
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

open ContinuousTimeSearch Complex InnerProductSpace Set

namespace ContinuousTimeSearchExamples

-- A coherent, nonuniform input: the oracle keeps its marked complex amplitude, with its phase.
example : let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 : ℂ) / 5, 4 * I / 5]
    oracle (1 : Fin 2) v = EuclideanSpace.single 1 (4 * I / 5) := by
  intro v; ext i; fin_cases i <;> norm_num [oracle, EuclideanSpace.inner_single_left, v]

-- Four labels, before certainty: t=π/3 gives 1/4 + (3/4)/4 = 7/16 rather than one.
example (w : Fin 4) : ‖searchState w (Real.pi / 3) w‖ ^ 2 = 7 / 16 := by
  rw [success_probability]; norm_num only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six, Real.cos_pi_div_six]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

-- Exact success is only up to phase. With four labels the final marked amplitude is i, not 1.
example (w : Fin 4) : searchState w Real.pi w = Complex.I := by
  rw [marked_amplitude]; dsimp only
  norm_num only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num, ← div_eq_mul_inv]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num [Complex.exp_neg, Complex.exp_pi_mul_I, neg_mul]

-- Any common driver on nine labels is too slow to succeed at time 1, even allowing the
-- output phase to depend on the hidden mark. The oracle-free reference is not fixed to uniform.
example (D : ℝ → (EuclideanSpace ℂ (Fin 9) →L[ℂ] EuclideanSpace ℂ (Fin 9)))
    (ψ : Fin 9 → ℝ → EuclideanSpace ℂ (Fin 9)) (φ : ℝ → EuclideanSpace ℂ (Fin 9))
    (hD : ∀ t ∈ Icc 0 1, (D t).toLinearMap.IsSymmetric) (init : ∀ w, ψ w 0 = φ 0)
    (hψ : ∀ w t, t ∈ Icc 0 1 → ‖ψ w t‖ = 1) (hφ : ∀ t ∈ Icc 0 1, ‖φ t‖ = 1)
    (dψ : ∀ w t, t ∈ Icc 0 1 → HasDerivWithinAt (ψ w)
      (-Complex.I • ((D t + oracle w) (ψ w t))) (Icc 0 1) t)
    (dφ : ∀ t ∈ Icc 0 1, HasDerivWithinAt φ (-Complex.I • D t (φ t)) (Icc 0 1) t) :
    ∃ w, ‖ψ w 1 w‖ ≠ 1 := by
  by_contra! h
  have ht := exact_search_time (by norm_num : (0 : ℝ) ≤ 1) D ψ φ hD init hψ hφ dψ dφ h
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at ht
  rw [show Real.sqrt 9 = 3 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at ht
  norm_num at ht

-- At dimension one the two spectral modes need not be linearly independent.
example (t : ℝ) : ‖searchState (0 : Fin 1) t 0‖ ^ 2 = 1 := by
  rw [success_probability]; simp

end ContinuousTimeSearchExamples
