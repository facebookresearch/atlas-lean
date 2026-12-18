/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LowRankSparseGCRF
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius

/-! # Tests of the genotype-conditioned Gaussian trait model -/

open LowRankSparseGCRF Matrix

-- One hidden coordinate induces both a trait correction and a different input correction.
example (F : Matrix (Fin 2) (Fin 1) ℝ) :
    latentEffect (1 : Matrix (Fin 1) (Fin 1) ℝ) F 1 = (1, F) := by
  simp [latentEffect]

-- The cross term distinguishes a positive input coefficient from a negative one.
example : negLogLik (p := 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (1, 1) = 4 ∧
    negLogLik (p := 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (1, -1) = 0 := by
  norm_num [negLogLik, Matrix.trace_one]

-- A zero latent matrix is allowed; a singular marginal precision is not.
example : ((1,0), (0,0)) ∈ feasible 2 1 ∧ ((1,0), (1,0)) ∉ feasible 2 1 := by
  have hn : ¬(0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := fun h => by simpa using h.det_pos
  simp [feasible, Matrix.PosDef.one, Matrix.PosSemidef.zero, hn]

-- The last stacked row is an input effect, not another trait entry.
example (S : Effects 2 1) (j : Fin 1) : stack S (Fin.natAdd 1 (1 : Fin 2)) j = S.2 1 j := by
  simp only [stack, Matrix.of_apply, Fin.append_right]

section ScalarEstimator

open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery Matrix.EckartYoungFrobenius

-- For a single entry, the sole possible singular value is its absolute value.
private theorem nuclearNorm_scalar (A : Matrix (Fin 1) (Fin 1) ℝ) : nuclearNorm A = |A 0 0| := by
  let T := toEuclideanLin A
  have hs : T.singularValues = Finsupp.single 0 (T.singularValues 0) := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [Finsupp.single_eq_of_ne hi]
      exact T.singularValues_of_finrank_le (by rw [finrank_euclideanSpace_fin]; omega)
  have h := frobSq_eq_sum_sq_singularSeq A
  change frobSq A = T.singularValues.sum _ at h
  rw [hs, Finsupp.sum_single_index (by norm_num)] at h
  simp only [frobSq, Fin.sum_univ_one] at h
  change T.singularValues.sum _ = _
  rw [hs, Finsupp.sum_single_index (by simp)]
  simpa only [abs_of_nonneg (T.singularValues_nonneg 0)] using
    (sq_eq_sq_iff_abs_eq_abs _ _).mp h.symm

private abbrev scalarPair (s l : ℝ) : Effects 0 1 × Effects 0 1 :=
  ((diagonal (fun _ => s), 0), (diagonal (fun _ => l), 0))

local notation "score" => objective (m := 0) (p := 1) 0 1 0 1 1
local notation "fits" => estimates (m := 0) (p := 1) 0 1 0 1 1

private theorem scalar_score (θ : Effects 0 1 × Effects 0 1) :
    score θ = -Real.log (θ.1.1 0 0 - θ.2.1 0 0) + (θ.1.1 0 0 - θ.2.1 0 0) +
      (|θ.1.1 0 0| + |θ.2.1 0 0|) := by
  have entry (M : Effects 0 1) : stack M 0 0 = M.1 0 0 :=
    Fin.append_left (fun r => M.1 r 0) (fun r => M.2 r 0) (0 : Fin 1)
  simp [objective, negLogLik, Matrix.trace_fin_one, nuclearNorm_scalar, entry]

-- Both decompositions give K = 1/2. The first is globally optimal; the second pays two extra.
example : scalarPair (1/2) 0 ∈ fits ∧ scalarPair (3/2) 1 ∈ feasible 0 1 ∧
    score (scalarPair (3/2) 1) = score (scalarPair (1/2) 0) + 2 ∧
    scalarPair (3/2) 1 ∉ fits := by
  have feas {s l : ℝ} (hk : 0 < s - l) (hl : 0 ≤ l) : scalarPair s l ∈ feasible 0 1 := by
    change (diagonal (fun _ : Fin 1 => s) - diagonal (fun _ => l)).PosDef ∧
      (diagonal (fun _ : Fin 1 => l)).PosSemidef
    rw [Matrix.diagonal_sub, Matrix.posDef_diagonal_iff, Matrix.posSemidef_diagonal_iff]
    exact ⟨fun _ => hk, fun _ => hl⟩
  have good : scalarPair (1/2) 0 ∈ feasible 0 1 := feas (by norm_num) (by norm_num)
  have alt : scalarPair (3/2) 1 ∈ feasible 0 1 := feas (by norm_num) (by norm_num)
  have val : score (scalarPair (1/2) 0) = -Real.log (1/2) + 1 := by
    rw [scalar_score]; norm_num [scalarPair]; ring
  have gap : score (scalarPair (3/2) 1) = score (scalarPair (1/2) 0) + 2 := by
    rw [val, scalar_score]; norm_num [scalarPair]; ring
  refine ⟨⟨good, isMinOn_iff.mpr ?_⟩, alt, gap, ?_⟩
  · intro θ hθ
    let k := θ.1.1 0 0 - θ.2.1 0 0
    have hk : 0 < k := hθ.1.diag_pos (i := 0)
    have hl : 0 ≤ θ.2.1 0 0 := hθ.2.diag_nonneg
    have hs : 0 ≤ θ.1.1 0 0 := by dsimp [k] at hk; linarith
    have bound := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) hk)
    rw [Real.log_mul (by norm_num) hk.ne'] at bound
    rw [val, scalar_score, abs_of_nonneg hl, abs_of_nonneg hs, one_div, Real.log_inv]
    dsimp [k] at bound
    linarith
  · intro h
    have worse := isMinOn_iff.mp h.2 _ good
    linarith

end ScalarEstimator
