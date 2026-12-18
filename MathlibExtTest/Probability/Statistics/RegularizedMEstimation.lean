/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.RegularizedMEstimation

/-! # Checks for regularized M-estimation -/

open MeasureTheory RegularizedMEstimation
open MathlibExt.Analysis.Convex.FenchelMoreau
open scoped RealInnerProductSpace

-- The minimum is attained at the input for a constant penalty, even a negative one.
example {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k τ : ℝ) (h : 0 < τ) :
    IsMoreauValue (fun _ ↦ k) u τ k := by
  refine ⟨h, ⟨u, by simp⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (by positivity))

example {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) (e : ℝ) :
    ¬ IsMoreauValue f u 0 e := fun h ↦ lt_irrefl _ h.1

-- The dual formulation specializes to the Euclidean pairing without extra scaling.
example {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    fenchelConj (fun x ↦ (f x : EReal)) (InnerProductSpace.toDual ℝ _ s) =
      ⨆ x, (⟪s, x⟫ : EReal) - f x := rfl

-- Joint independence gives both of the separate design independence statements in the setup.
example (M : Model) (n : ℕ+) :
    ProbabilityTheory.IndepFun Prod.fst (fun p ↦ p.2.1) (M.law n) ∧
    ProbabilityTheory.IndepFun Prod.fst (fun p ↦ p.2.2) (M.law n) :=
  ⟨(M.design_indep n).comp measurable_id measurable_fst,
    (M.design_indep n).comp measurable_id measurable_snd⟩

example (M : Model) (n : ℕ+) : IsProbabilityMeasure (M.auxiliaryLaw n) := by
  have : IsProbabilityMeasure ((M.law n).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr (M.prob n)
  unfold Model.auxiliaryLaw
  infer_instance

-- Comparing any chosen minimizer to the true signal leaves just the noise in the loss.
example (M : Model) (n : ℕ+) (A : Matrix (Fin (M.m n)) (Fin n) ℝ)
    (x₀ xHat : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (M.m n)))
    (h : M.IsEstimator n A x₀ z xHat) :
    M.loss n (observation A x₀ z - A.toEuclideanLin xHat) + M.lam * M.f n xHat ≤
      M.loss n z + M.lam * M.f n x₀ := by
  simpa [observation] using h (Set.mem_univ x₀)

example (n : ℕ+) (x y : EuclideanSpace ℝ (Fin n)) :
    squaredError x y * n = ‖x - y‖ ^ 2 := by
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.ne_zero)

-- Zero summaries give a polynomial in both radii for fixed positive scales. This
-- checks the two one-sided limits including their common corner.
example : IsScalarObjective 1 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun α t β u ↦ ((β * t / 2 - α * u / 2 - α * β ^ 2 / (2 * u) : ℝ) : EReal)) := by
  refine ⟨zero_lt_one, zero_lt_one, ?_⟩
  intro t u _ht hu
  refine ⟨by simp, ?_, ?_⟩
  all_goals
    intro r _hr
    apply EReal.tendsto_coe.mpr
    apply Continuous.continuousWithinAt
    fun_prop (disch := positivity)

-- The choice α = 0 is allowed, and the opponent may pick β = 0 at any positive scale.
example (D : ℝ → ℝ → ℝ → ℝ → EReal) (c : EReal)
    (upper : ∀ β u, 0 ≤ β → 0 < u → D 0 1 β u ≤ c)
    (lower : ∀ α t, 0 ≤ α → 0 < t → c ≤ D α t 0 1) : scalarPerformance D = c := by
  apply le_antisymm
  · refine iInf₂_le_of_le 0 le_rfl (iInf₂_le_of_le 1 zero_lt_one ?_)
    exact iSup₂_le fun β hβ ↦ iSup₂_le fun u hu ↦ upper β u hβ hu
  · refine le_iInf₂ fun α hα ↦ le_iInf₂ fun t ht ↦ ?_
    exact le_iSup₂_of_le 0 le_rfl (le_iSup₂_of_le 1 zero_lt_one (lower α t hα ht))
