/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LowRankSparseGCRF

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
