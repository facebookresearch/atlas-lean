/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.GaussianGLSLikelihood

open Matrix WithLp MetaMathlibExt
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge

/- With one observation and a known offset the optimum is the observation minus the offset. -/
example (c y b : Fin 1 → ℝ) (h : b ≠ y - c) :
    multivariateGaussianPDFReal (toLp 2 (c + b)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (toLp 2 y) <
      multivariateGaussianPDFReal (toLp 2 y) 1 (toLp 2 y) := by
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hX : LinearIndependent ℝ I.col :=
    Matrix.mulVec_injective_iff.mp <| by intro u v huv; simpa [I] using huv
  have fit : glsEstimator I I (y - c) = y - c := by simp [glsEstimator, glsMatrix, I]
  have hs := gaussianPDF_lt_at_glsEstimator I (V := I) Matrix.PosDef.one hX c y
    (hb := fun heq => h (heq.trans fit))
  simpa [fit, I, add_sub_cancel] using hs
