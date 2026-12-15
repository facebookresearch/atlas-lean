/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Analysis.WignerSemicircle
import MathlibExt.Probability.WignerSemicircle.ExpectedMoments
import MathlibExt.Probability.WignerSemicircle.WalkBounds
import MathlibExt.Probability.WignerSemicircle.WalkCatalan

open MathlibExt.Probability.WignerSemicircle
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

-- The closed walk `0 → 1 → 0 → 2 → 0` traverses the edges `{0, 1}` and `{0, 2}`, each twice,
-- and visits three vertices: the extremal case of the vertex bound `2 · 3 = 4 + 2`.
example : walkEdges (![0, 1, 0, 2] : Fin 4 → ℕ) = {(0, 1), (0, 2)} := by
  decide +kernel

example : edgeMult (![0, 1, 0, 2] : Fin 4 → ℕ) (0, 2) = 2 := by
  decide +kernel

example : 2 * (walkVertices (![0, 1, 0, 2] : Fin 4 → ℕ)).card = 4 + 2 := by
  decide +kernel

-- A step from a vertex to itself is a loop, written `(v, v)`.
example : walkEdge (![3, 3] : Fin 2 → ℕ) 0 = (3, 3) := by
  decide +kernel

-- On three labels, the tree-type closed walks of length 2 are the 6 walks `a → b → a`, `a ≠ b`.
example : (Finset.univ.filter fun w : Fin (2 * 1) → Fin 3 =>
      (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) ∧
        (walkVertices (fun t => (w t : ℕ))).card = 1 + 1).card = 6 := by
  rw [card_filter_treeWalks one_pos]
  simp [catalan_one, Nat.descFactorial]

-- For `k = 0` the only walk is the empty one, so the trace moment is `n⁻¹` rather than the
-- semicircle moment `1`: this is why the moment statements assume `0 < k`.
example {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    traceMoment X n 0 ω = (n : ℝ)⁻¹ := by
  simp [traceMoment]

-- The empirical spectral measure of a Wigner matrix is a probability measure, via the instance.
example {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalSpectralMeasureHerm (wignerMatrix_isHermitian X (n + 1) ω) Set.univ = 1 :=
  measure_univ

-- The semicircle law applied to the bounded continuous test function `cos`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    (hint : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∫ x, Real.cos x ∂(empiricalSpectralMeasureHerm
        (wignerMatrix_isHermitian X (n + 1) ω)).map (fun x : ℝ => x / Real.sqrt (n + 1 : ℕ)))
      atTop (𝓝 (∫ x, Real.cos x ∂semicircleLaw)) := by
  filter_upwards [wigner_semicircle μ X hmeas hindep hiid hint hsq hmean hvar] with ω hω
  exact hω Real.cos Real.continuous_cos
    ⟨1, fun x => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one x)⟩

section ExpectedMoments

open MathlibExt.Probability.WignerMatrixMomentsWanted

-- For `k = 0` the normalized trace `N⁻¹ tr X_N⁰` is `1`, the semicircle moment `∫ x⁰ dσ`, once
-- `N ≥ 1`, while `traceMoment X N 0 = N⁻¹` (above): the moments of `X_N` need no `0 < k`.
example {Ω : Type*} (Z : ℕ → ℕ → Ω → ℝ) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ 0) = 1 := by
  simp [Matrix.trace_one, hN.ne']

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (Z : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, i ≤ j → Measurable (Z i j))
  (hindep : iIndepFun (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => Z p.1.1 p.1.2) P)
  (hoff : ∀ i j i' j', i < j → i' < j' → IdentDistrib (Z i j) (Z i' j') P P)
  (hdiag : ∀ i i', IdentDistrib (Z i i) (Z i' i') P P)
  (hmom : ∀ i j, i ≤ j → ∀ k : ℕ, Integrable (fun ω => Z i j ω ^ k) P)
  (hmean : ∀ i j, i ≤ j → ∫ ω, Z i j ω ∂P = 0)
  (hvar : ∀ i j, i < j → ∫ ω, Z i j ω ^ 2 ∂P = 1)
include hmeas hindep hoff hdiag hmom hmean hvar

-- The second moment tends to the Catalan number `C₁ = 1`, whatever the law of the diagonal
-- entries.
example : Tendsto (fun N : ℕ => ∫ ω, (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ 2) ∂P)
    atTop (𝓝 1) := by
  have h := tendsto_expected_moment_wignerMatrixReal P Z hmeas hindep hoff hdiag hmom hmean hvar 2
  rwa [show ∫ x, x ^ 2 ∂semicircleReal = 1 by
    simpa using integral_pow_two_mul_semicircleReal 1] at h

-- The fourth moment tends to `C₂ = 2`.
example : Tendsto (fun N : ℕ => ∫ ω, (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ 4) ∂P)
    atTop (𝓝 2) := by
  have h := tendsto_expected_moment_wignerMatrixReal P Z hmeas hindep hoff hdiag hmom hmean hvar 4
  rwa [show ∫ x, x ^ 4 ∂semicircleReal = 2 by
    simpa [catalan_two] using integral_pow_two_mul_semicircleReal 2] at h

-- The odd moments tend to `0`.
example : Tendsto (fun N : ℕ => ∫ ω, (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ 3) ∂P)
    atTop (𝓝 0) := by
  have h := tendsto_expected_moment_wignerMatrixReal P Z hmeas hindep hoff hdiag hmom hmean hvar 3
  rwa [show ∫ x, x ^ 3 ∂semicircleReal = 0 by
    simpa using integral_pow_two_mul_add_one_semicircleReal 1] at h

end ExpectedMoments
