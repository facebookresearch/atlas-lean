/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GaussianFittedPredictionRisk
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory Matrix WithLp

namespace GaussianFittedPredictionRiskTest

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
private noncomputable def chooseFit (y : E) : E := toLp 2 ![y 0, 17]

private lemma apply_X (b : E) :
    X.toEuclideanLin b = toLp 2 ![b 0, 0] := by
  ext i
  fin_cases i <;>
    simp [X, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply]

private lemma residual_sq (y b : E) :
    ‖y - X.toEuclideanLin b‖ ^ 2 = (y 0 - b 0) ^ 2 + (y 1) ^ 2 := by
  rw [apply_X, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply]

private lemma rank_X : X.rank = 1 := by
  rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.univ_fin2]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

example (β : E) :
    let e := fun z : E =>
      ‖X.toEuclideanLin (chooseFit (X.toEuclideanLin β + z)) - X.toEuclideanLin β‖ ^ 2
    HasLaw e (chiSquareMeasure 1) (stdGaussian E) ∧
      (∫ z, e z ∂stdGaussian E) = 1 := by
  intro e
  have fits (y b : E) :
      ‖y - X.toEuclideanLin (chooseFit y)‖ ≤ ‖y - X.toEuclideanLin b‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [residual_sq, residual_sq]
    simp only [chooseFit, PiLp.toLp_apply, Matrix.cons_val_zero, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    linarith only [sq_nonneg (y 0 - b 0)]
  have h := (InformationTheory.gaussian_fitted_prediction_risk X).2 chooseFit fits β
  exact ⟨by simpa only [rank_X, ite_eq_right (by decide : ¬ (1 : ℕ) = 0)] using h.1,
    by simpa only [rank_X, Nat.cast_one] using h.2.2⟩

/-- The existence clause on its own: the rank-one diagonal design has a continuous
least-squares selector. -/
example : ∃ T : E → E, Continuous T ∧
    ∀ y b, ‖y - X.toEuclideanLin (T y)‖ ≤ ‖y - X.toEuclideanLin b‖ :=
  (InformationTheory.gaussian_fitted_prediction_risk X).1

/-- Rank zero: for the zero design every selector is a least-squares selector, and its
prediction loss has law the unit point mass at zero, is integrable and has mean zero. -/
example (T : E → E) (β : E) :
    let A := (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    let e := fun z : E => ‖A (T (A β + z)) - A β‖ ^ 2
    HasLaw e (Measure.dirac 0) (stdGaussian E) ∧ Integrable e (stdGaussian E) ∧
      (∫ z, e z ∂stdGaussian E) = 0 := by
  intro A e
  have fits (y b : E) : ‖y - A (T y)‖ ≤ ‖y - A b‖ := by simp [A]
  have h := (InformationTheory.gaussian_fitted_prediction_risk
    (0 : Matrix (Fin 2) (Fin 2) ℝ)).2 T fits β
  simp only [Matrix.rank_zero, ite_true, Nat.cast_zero] at h
  exact h

end GaussianFittedPredictionRiskTest
