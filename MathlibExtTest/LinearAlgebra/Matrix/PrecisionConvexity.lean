/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NuclearNormRecovery
import MathlibExt.LinearAlgebra.Matrix.PrecisionConvexity

/-! # Precision and penalty convexity at equal weights -/

open Matrix MathlibExt.LinearAlgebra.Matrix.LowRankRecovery

example {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  simpa using nuclearNorm_smul_add_le A B (a := 1) (b := 1) zero_le_one zero_le_one

example {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (1/2 : ℝ) * Real.log A.det + (1/2 : ℝ) * Real.log B.det ≤
      Real.log ((1/2 : ℝ) • A + (1/2 : ℝ) • B).det :=
  concaveOn_log_det_posDef.2 hA hB (by norm_num) (by norm_num) (by norm_num)
