/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RankCodeMeanLength
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

open InformationTheory

-- At a uniform binary source the two words have lengths zero and one, not one and one.
example : (∑ i : Fin 2, (PMF.uniformFintype (Fin 2) i).toReal * (Nat.log 2 (i.val+1) : ℝ)) =
    1/2 := by
  norm_num [Fin.sum_univ_two, PMF.uniformFintype_apply, show Nat.log 2 2 = 1 by decide]

example := rank_code_mean_length (PMF.uniformFintype (Fin 2)) (by
  intro i j _; simp [PMF.uniformFintype_apply])
