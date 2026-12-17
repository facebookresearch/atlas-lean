/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GaussianWhitening

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

-- A nonidentity covariance, including different scales in the two coordinates.
example :
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 9]
    MeasurePreserving (toEuclideanLin (CFC.sqrt S)⁻¹) (multivariateGaussian 0 S)
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  apply measurePreserving_whitenMultivariateGaussian
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

-- Two independent three-dimensional draws contribute six degrees of freedom.
example :
    let ν := multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    HasLaw (fun z : Fin 2 → EuclideanSpace ℝ (Fin 3) => ∑ i, ‖z i‖ ^ 2)
      (chiSquareMeasure 6) (Measure.pi fun _ => ν) := by
  intro ν
  have hm (i : Fin 2) := (measurePreserving_eval (fun _ : Fin 2 => ν) i).hasLaw
  have hi : iIndepFun (fun i (z : Fin 2 → EuclideanSpace ℝ (Fin 3)) => z i)
      (Measure.pi fun _ => ν) := iIndepFun_pi (X := fun _ x => x) (fun _ => by fun_prop)
  simpa only [Fintype.card_fin] using hasLaw_sum_norm_sq_standardGaussian (ι := Fin 2) (m := 3)
    (X := fun i (z : Fin 2 → EuclideanSpace ℝ (Fin 3)) => z i) (by decide) hm hi
