/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sequence.KalmanInnovations

open MeasureTheory ProbabilityTheory Matrix Cslib.MachineLearning.Sequence.KalmanFilter
open scoped MatrixOrder Matrix.Norms.L2Operator

-- With a perfectly known scalar state the gain stays zero: even nonzero regressors leave both
-- normalized innovations equal to their input noises.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (v : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
    (hin : HasLaw (fun ω => ((0 : EuclideanSpace ℝ (Fin 1)), fun i : Fin 2 => v i ω))
      ((multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        (Measure.pi fun _ => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))) μ) :
    HasLaw (fun ω (i : Fin 2) => v i ω)
      (Measure.pi fun _ => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) μ := by
  have h := hasLaw_normalizedInnovationPath 2 (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    Matrix.PosDef.one (fun _ => 0) Matrix.PosSemidef.zero (fun _ _ => 0) v hin
    (by simp) (by simp)
  simpa [MetaMathlibExt.toEuclideanLin_one_apply] using h
