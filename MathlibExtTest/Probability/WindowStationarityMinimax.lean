/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WindowStationarityMinimax
import Mathlib.Tactic

/-! # Minimax stationarity of a finite time window

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk rows and Definition 2.50, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan gives finite transition rows, stationarity and event distance. The minimax weighting and sharp path witnesses for a time-averaged law are derived here. -/

open MathlibExt.Probability.WindowStationarityMinimax Finset
namespace WindowStationarityMinimaxTest
-- A two-time window places three quarters at its first time. The threshold event just
-- beyond that time has a larger defect than the half guaranteed by uniform weights.
private noncomputable def w (i : Fin 2) : ℝ := if i=0 then 3/4 else 1/4
private def a (i : Fin 3) : ℝ := if i=0 then 0 else 1
example : defect w a=3/4 := by norm_num [defect,w,a,Fin.sum_univ_two]
end WindowStationarityMinimaxTest
