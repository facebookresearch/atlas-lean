/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CollisionFreePathVacancyOdds
import Mathlib.Tactic

/-! # Vacancy calibration after rejecting all collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary addresses and collisions, pp. 66–67. Vadhan discusses dictionary addressing. The conditional path-vacancy measurement and its inverse are proved here. -/

open MathlibExt.Combinatorics.CollisionFreePathVacancyOdds
namespace CollisionFreePathVacancyOddsTest
example : vacancy (fun _ : Fin 2 ↦ (1/3:ℝ)) 1=2/9 := by norm_num [vacancy,Fin.prod_univ_two]
end CollisionFreePathVacancyOddsTest
