/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.MachineLearning.LatentVariable.ICluster
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests on centered real arrays; no data or fitted parameters are imported. -/

open Cslib.MachineLearning.LatentVariable.SharedGaussianScores
open Cslib.MachineLearning Matrix MeasureTheory ProbabilityTheory

namespace SharedGaussianScoresTest

private def both : Model 2 2 1 := ⟨id, Matrix.of fun _ _ => 1, fun _ => 1, fun _ => zero_lt_one⟩
private def alone : Model 1 1 1 := ⟨id, Matrix.of fun _ _ => 1, fun _ => 1, fun _ => zero_lt_one⟩

private theorem shared_signal (i j : Fin 2) : (both.W * both.Wᵀ) i j = 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
  simp [both]

private theorem single_signal (i j : Fin 1) : (alone.W * alone.Wᵀ) i j = 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
  simp [alone]

/-- Equal unit loadings give the pooled score `(x + y)/3`, not two separately shrunken scores. -/
private theorem pooled (x y : ℝ) :
    both.score (WithLp.toLp 2 ![x, y]) = WithLp.toLp 2 ![(x + y) / 3] := by
  let v : Fin 2 → ℝ := ![(2*x-y)/3, (2*y-x)/3]
  have hx : both.covariance *ᵥ v = ![x, y] := by
    funext i
    fin_cases i <;> simp only [Model.covariance, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.add_apply, shared_signal] <;> norm_num [diagonal, both, v] <;> ring
  rw [← hx, Model.score_covariance_mulVec]
  congr 1
  funext i
  fin_cases i
  simp [both, mulVec, dotProduct, Fin.sum_univ_two, v]
  ring

private theorem separate (x : ℝ) :
    alone.score (WithLp.toLp 2 ![x]) = WithLp.toLp 2 ![x / 2] := by
  have hx : alone.covariance *ᵥ ![x/2] = ![x] := by
    ext i
    fin_cases i
    simp only [Model.covariance, mulVec, dotProduct, Fin.sum_univ_one, Matrix.add_apply,
      single_signal]
    norm_num [diagonal, alone]
    ring
  rw [← hx, Model.score_covariance_mulVec]
  congr 1
  ext i
  simp [alone, mulVec, dotProduct]

/-- At `(3,0)` both separately evaluated scores differ from the pooled score. -/
example : let z := (both.score (WithLp.toLp 2 ![3, 0])) 0
    z = 1 ∧ z ≠ (alone.score (WithLp.toLp 2 ![3])) 0 ∧
      z ≠ (alone.score (WithLp.toLp 2 ![0])) 0 := by
  dsimp only
  rw [pooled, separate, separate]
  norm_num

/-- The two features in different views are correlated despite independent errors. -/
example : both.covariance 0 1 = 1 := by
  rw [Model.covariance_cross both (i := 0) (j := 1) (by decide)]
  simp [both]

/-- Outside the model's strict positivity, these same shared loadings alone are singular. -/
example : (both.W * both.Wᵀ + diagonal (fun _ => (0 : ℝ))).det = 0 := by
  simp [det_fin_two, shared_signal]

/-- Two centered columns receive opposite fitted scores and distinct nearest-center labels. -/
example :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 3; 0, 0]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]]
    KMeans.Nearest (fun j => WithLp.toLp 2 ((both.fittedScores X).col j)) c id := by
  intro X c j k
  dsimp only [id_eq]
  rw [both.fittedScores_col]
  have h (j : Fin 2) : both.score (WithLp.toLp 2 (X.col j)) = c j := by
    fin_cases j
    · change both.score (WithLp.toLp 2 ![-3, 0]) = WithLp.toLp 2 ![-1]
      rw [pooled]
      norm_num
    · change both.score (WithLp.toLp 2 ![3, 0]) = WithLp.toLp 2 ![1]
      rw [pooled]
      norm_num
  rw [h]
  simp

/-- A collapsed loading gives a zero score, but positive noise still makes the covariance a unit. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    let m : Model 2 2 1 := { both with W := 0 }
    m.score x = 0 ∧ IsUnit m.covariance := by
  intro m
  refine ⟨?_, m.covariance_posDef.isUnit⟩
  simp [m, Model.score]

/-- Changing only the optional penalty changes the complete criterion, not the shared score. -/
example (X : Matrix (Fin 2) (Fin 2) ℝ) (Z : Matrix (Fin 1) (Fin 2) ℝ) :
    both.completeCriterion 1 X Z = both.completeCriterion 0 X Z - 2 := by
  simp [Model.completeCriterion, both, Fin.sum_univ_two]

/-- The joint array measure on two matched columns gives the second view variance two. -/
example : (LatentVariable.iClusterModel both 2).map
    (fun p => p.2 1 (⟨1, rfl⟩ : {i // both.view i = 1}) 0) =
      ProbabilityTheory.gaussianReal 0 2 := by
  rw [LatentVariable.iClusterModel_entry]
  norm_num [both]

/-- With two *independent* standard factors (identity loadings), the same shared-score API
returns separate coordinates. Contrast with `pooled`, whose single coordinate uses both views. -/
example : let independent : Model 2 2 2 := ⟨id, 1, fun _ => 1, fun _ => zero_lt_one⟩
    independent.score (WithLp.toLp 2 ![3, 0]) = WithLp.toLp 2 ![3 / 2, 0] := by
  intro independent
  let v : Fin 2 → ℝ := ![3 / 2, 0]
  have hx : independent.covariance *ᵥ v = ![3, 0] := by
    change ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + 1) *ᵥ v = _
    rw [transpose_one, Matrix.mul_one, add_mulVec, one_mulVec]
    funext i
    fin_cases i <;> norm_num [v]
  rw [← hx, Model.score_covariance_mulVec]
  simp [independent, v]

/-- With no columns or latent coordinates both criteria vanish and the sole variance is feasible. -/
example : let trivial : Model 1 1 0 := ⟨id, 0, fun _ => 1, fun _ => zero_lt_one⟩
    trivial.IsMStep 1 (0 : Matrix (Fin 1) (Fin 0) ℝ) trivial := by
  intro trivial
  refine ⟨?_, rfl, fun k => k.elim0⟩
  intro other _
  simp [Model.emObjective]

/-- The guarded update is nonempty on a centered two-column array. With one feature and no
latent coordinates the update is the ordinary variance of `(-1,1)`, equal to one. -/
example :
    let m : Model 1 1 0 := ⟨id, 0, fun _ => 1, fun _ => zero_lt_one⟩
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]
    ∃ p, m.sparseStep 1 X = some p ∧ p.ψ 0 = 1 := by
  intro m X
  classical
  have hv (i : Fin 1) : ((X * Xᵀ - (m.W * m.fittedScores X) * Xᵀ) i i) / 2 = 1 := by
    fin_cases i
    norm_num [m, X, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Function.swap, vecHead,
      vecTail]
  simp only [Model.sparseStep]
  split
  · exact ⟨_, rfl, by simpa using hv 0⟩
  · rename_i bad
    exact (bad ⟨by decide, by simp, fun i => (hv i).symm ▸ (zero_lt_one : (0 : ℝ) < 1),
      fun k => k.elim0⟩).elim

/-- An empty array cannot take an update: no division by its column count is licensed. -/
example : both.sparseStep 0 (0 : Matrix (Fin 2) (Fin 0) ℝ) = none := by
  simp [Model.sparseStep]

/-- Views need not have equal widths or common noise. A one-feature view and a two-feature
view have cross-covariances of opposite behavior: one is negative and one vanishes. -/
example : let m : Model 2 3 1 := ⟨![0, 1, 1], !![1; -2; 0], ![1, 4, 9],
      fun i => by fin_cases i <;> norm_num⟩
    m.covariance 0 1 = -2 ∧ m.covariance 0 2 = 0 ∧ m.covariance 1 1 = 8 := by
  intro m
  norm_num [m, Model.covariance, Matrix.add_apply, Matrix.mul_apply, transpose_apply, diagonal,
    Function.swap, vecHead]

private def centeredPair : Matrix (Fin 1) (Fin 2) ℝ := !![-2, 2]

private theorem example_gain : alone.Wᵀ * alone.covariance⁻¹ = !![1 / 2] := by
  have h := separate 1
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
  change (∑ k, (alone.Wᵀ * alone.covariance⁻¹) 0 k * (![1] : Fin 1 → ℝ) k) = 1 / 2 at h0
  ext i j
  fin_cases i; fin_cases j
  simpa using h0

private theorem example_scatter : alone.scoreScatter centeredPair = !![3] := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Model.scoreScatter, Model.fittedScores, example_gain]
  norm_num [centeredPair, Matrix.mul_apply, Fin.sum_univ_two, alone, transpose_apply,
    Function.swap, vecHead, vecTail]

/-- At the centered array the two fitted squares sum to two. Adding the covariance twice
returns three. Adding it just once instead would give five halves. -/
example : let Z := alone.fittedScores centeredPair
    let V := (1 : Matrix (Fin 1) (Fin 1) ℝ) - alone.Wᵀ * alone.covariance⁻¹ * alone.W
    alone.scoreScatter centeredPair 0 0 = 3 ∧ (V + Z * Zᵀ) 0 0 = 5 / 2 ∧
      alone.scoreScatter centeredPair 0 0 ≠ (V + Z * Zᵀ) 0 0 := by
  dsimp only
  rw [example_scatter]
  simp only [Model.fittedScores, example_gain]
  norm_num [alone, centeredPair, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
    Function.swap, vecHead, vecTail]

/-- Even for nonempty score space, an empty sample has zero conditional scatter. -/
example : (both.sampleLaw 0)[fun u => ∑ j, (u j).1 0 * (u j).1 0 |
    MeasurableSpace.comap (fun u (j : Fin 0) => both.observe (u j)) inferInstance]
      =ᵐ[both.sampleLaw 0] fun _ => (0 : ℝ) := by
  refine (both.condExp_scatter_given_array (n := 0) 0 0).trans ?_
  simp [Model.scoreScatter, Model.fittedScores]

private theorem inv_three : (!![3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 3] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i; fin_cases j
  norm_num [Matrix.mul_apply]

/-- The nondegenerate E-step has scatter `3`. Its regression proposal is `4/3`, so a threshold
of `2` would erase the only loading column. It is not normalized using division by zero. -/
private theorem thresholded_column : alone.sparseStep 2 centeredPair = none := by
  classical
  simp only [Model.sparseStep, example_scatter, inv_three, Model.fittedScores, example_gain]
  split
  · rename_i ok
    exfalso
    apply ok.2.2.2 0
    ext i
    fin_cases i
    norm_num [SoftThresholdBlock.residual, centeredPair, Matrix.mul_apply, Fin.sum_univ_two,
      transpose_apply, Function.swap, vecHead, vecTail, Matrix.col]
  · rfl

/-- At threshold one, the same proposal survives. Its noise update is `2` and the returned
loading is normalized, rather than the raw regression proposal. -/
example : ∃ p, alone.sparseStep 1 centeredPair = some p ∧ p.ψ 0 = 2 ∧
    ‖WithLp.toLp 2 (p.W.col 0)‖ = 1 := by
  classical
  have hv (i : Fin 1) : ((centeredPair * centeredPairᵀ -
      (alone.W * alone.fittedScores centeredPair) * centeredPairᵀ) i i) / 2 = 2 := by
    fin_cases i
    simp only [Model.fittedScores, example_gain]
    norm_num [alone, centeredPair, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Function.swap, vecHead, vecTail]
  have witness : ∃ p, alone.sparseStep 1 centeredPair = some p := by
    simp only [Model.sparseStep, example_scatter, inv_three, Model.fittedScores, example_gain]
    split
    · exact ⟨_, rfl⟩
    · rename_i bad
      apply False.elim (bad ?_)
      refine ⟨by decide, by norm_num, ?_, ?_⟩
      · intro i
        have hi := hv i
        simp only [Model.fittedScores, example_gain] at hi
        exact hi.symm ▸ (by norm_num : (0 : ℝ) < 2)
      · intro k hz
        fin_cases k
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) hz
        norm_num [SoftThresholdBlock.residual, centeredPair, Matrix.mul_apply, Fin.sum_univ_two,
          transpose_apply, Function.swap, vecHead, vecTail, Matrix.col, Real.sign_of_pos] at h0
  obtain ⟨p, hp⟩ := witness
  refine ⟨p, hp, ?_, (alone.sparseStep_normalized hp).2 0⟩
  dsimp only [Model.sparseStep] at hp
  split at hp
  · cases hp
    exact hv 0
  · contradiction

/-- Under the *joint output law*, the returned latent coordinate has covariance one with the
other view in its own column but zero with that view in another column. A zero latent output
or reuse of column zero's factor in column one breaks these checks. -/
example :
    let P := LatentVariable.iClusterModel both 2
    let row : {i // both.view i = (1 : Fin 2)} := ⟨1, rfl⟩
    cov[fun p => p.1 0 0, fun p => p.2 1 row 0; P] = 1 ∧
      cov[fun p => p.1 0 0, fun p => p.2 1 row 1; P] = 0 := by
  intro P row
  constructor
  · simpa [P, both] using
      LatentVariable.iClusterModel_latent_observed_covariance (n := 2) both 0 1 row 0 0
  · simpa [P] using
      LatentVariable.iClusterModel_latent_observed_covariance (n := 2) both 0 1 row 0 1

end SharedGaussianScoresTest
