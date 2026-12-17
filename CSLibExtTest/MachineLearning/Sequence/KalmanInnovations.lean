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

-- With a perfectly known scalar state the two innovations equal the input noises. The covariance
-- jumps at time 3, violating the update after the two-observation window; this does not matter.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (v : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
    (hin : HasLaw (fun ω => ((0 : EuclideanSpace ℝ (Fin 1)), fun i : Fin 2 => v i ω))
      ((multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        (Measure.pi fun _ => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))) μ) :
    HasLaw (fun ω (i : Fin 2) => v i ω)
      (Measure.pi fun _ => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) μ := by
  let P (t : ℕ) : Matrix (Fin 1) (Fin 1) ℝ := if t = 3 then 1 else 0
  have h := hasLaw_normalizedInnovationPath 2 (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    Matrix.PosDef.one P Matrix.PosSemidef.zero (fun _ _ => 0) v hin
    (by
      intro t ht
      simp [P, show t ≠ 3 by omega, show t + 1 ≠ 3 by omega])
    (by
      intro t ht ω
      simp [P, show t ≠ 3 by omega])
  have hout (i : Fin 2) : (i : ℕ) ≠ 3 := by omega
  simpa [P, hout, MetaMathlibExt.toEuclideanLin_one_apply] using h
