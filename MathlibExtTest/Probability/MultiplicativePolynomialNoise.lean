/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MultiplicativePolynomialNoise

@[expose] public section

open MvPolynomial ProbabilityTheory

-- Multiplicative perturbations have zero first-order variance at the zero input, even for X.
example : (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun z =>
    deriv (fun ε : ℝ => eval (fun i => (1 + ε * z i) * (0 : Fin 1 → ℝ) i) (X 0)) 0) =
      gaussianReal 0 0 := by
  simpa using map_deriv_eval_multiplicative_noise (X (0 : Fin 1)) (0 : Fin 1 → ℝ)
