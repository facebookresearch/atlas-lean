/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FujiwaraAlgoet
import Mathlib.Tactic.NormNum

open Matrix Complex PauliMatrix MatrixMap
open scoped Matrix PauliMatrix
noncomputable section
namespace FujiwaraAlgoetExamples

-- A point in the interior of the face opposite the identity vertex: all three scalings
-- are negative, but the channel is the uniform mixture of the X, Y and Z conjugations.
example : ∃ F : CPTPMap (Fin 2) (Fin 2), ∀ A,
    F.map A = (1/3 : ℝ) • (σ1 * A * σ1) + (1/3 : ℝ) • (σ2 * A * σ2) +
      (1/3 : ℝ) • (σ3 * A * σ3) := by
  let t : ℝ := -(1/3)
  obtain ⟨F, hI, hX, hY, hZ⟩ := (exists_pauliDiagonal_channel_iff t t t).2 (by norm_num [t])
  refine ⟨F, fun A ↦ ?_⟩
  rw [(fujiwara_algoet F.map t t t hI hX hY hZ).2.1 A]
  norm_num [Fin.sum_univ_four, fujiwaraAlgoetWeights, t]

-- Transposition fixes I,X,Z and negates Y. It violates the second absolute-value bound.
example : ¬ MatrixMap.IsCompletelyPositive
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap := by
  let F : MatrixMap (Fin 2) (Fin 2) ℂ :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap
  have hI : F 1 = 1 := Matrix.transpose_one
  have hX : F σ1 = ((1 : ℝ) : ℂ) • σ1 := by
    change σ1ᵀ = _; norm_num [PauliMatrix.pauliMatrix, Matrix.eta_fin_two]
  have hY : F σ2 = ((-1 : ℝ) : ℂ) • σ2 := by
    change σ2ᵀ = _; norm_num [PauliMatrix.pauliMatrix, Matrix.eta_fin_two]
  have hZ : F σ3 = ((1 : ℝ) : ℂ) • σ3 := by
    change σ3ᵀ = _; norm_num [PauliMatrix.pauliMatrix, Matrix.eta_fin_two]
  intro h
  have hb := (fujiwara_algoet F 1 (-1) 1 hI hX hY hZ).2.2.2.2.mp h
  norm_num at hb

-- The other absolute-value bound rules out reversing all three signs, even though
-- each scaling has magnitude one and the second bound holds.
example : ¬∃ F : CPTPMap (Fin 2) (Fin 2), F.map 1 = 1 ∧ F.map σ1 = (-1 : ℂ) • σ1 ∧
    F.map σ2 = (-1 : ℂ) • σ2 ∧ F.map σ3 = (-1 : ℂ) • σ3 := by
  intro h
  have hh := (exists_pauliDiagonal_channel_iff (-1) (-1) (-1)).1 (by simpa using h)
  norm_num at hh

end FujiwaraAlgoetExamples
