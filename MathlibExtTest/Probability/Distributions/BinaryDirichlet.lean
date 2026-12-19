/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.BinaryDirichlet

open ProbabilityTheory

example : (betaMeasure 1 3).map (fun x ↦ 1 - x) = betaMeasure 3 1 := map_one_sub_betaMeasure ..

example : dirichletMeasure ![(3 : ℝ), 1] =
    (betaMeasure 3 1).map (fun x : ℝ ↦ ![x, 1 - x]) :=
  dirichletMeasure_fin_two_eq_map_beta (by norm_num) (by norm_num)
