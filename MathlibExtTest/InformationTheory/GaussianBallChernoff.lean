/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianBallChernoff

open InformationTheory MeasureTheory Real ProbabilityTheory

-- The Gaussian unit disk in two dimensions has probability at most exp(1/2)/2.
example : (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real
    {z | (∑ i, (z i)^2) ≤ 1} ≤ exp (1 / 2) / 2 := by
  have h := (gaussian_ball_chernoff 2 (r := 1) (by norm_num) (by norm_num)).2
  norm_num [sq_sqrt] at h ⊢; linarith
