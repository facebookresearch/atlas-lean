/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryFillStoppingMasses
import Mathlib.Tactic

/-! # Optimal stationary stopping by mass filling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and Lemma 2.51, pp. 35–37. Vadhan defines a hitting-time quantile and proves convergence to uniform on regular graphs. The finite-time stationary filling construction and optimality criterion here are local. -/

open MathlibExt.Probability.StationaryFillStoppingMasses Finset
namespace StationaryFillStoppingMassesTest
-- From the point mass at false the first step gives masses (3/4,1/4). The largest
-- uniform sublaw has mass one half, leaving the residual (1/2,0), not the uniform law.
private def start (i : Bool) : ℝ := if i then 0 else 1
private noncomputable def P (i j : Bool) : ℝ := if i=j then 3/4 else 1/4
private noncomputable def π (_ : Bool) : ℝ := 1/2
example : filled π (push P start) = 1/2 := by
  apply le_antisymm
  · exact (inf'_le _ (mem_univ true)).trans (by norm_num [push,P,start,π,Fintype.sum_bool])
  · apply le_inf'; intro i _; cases i <;> norm_num [push,P,start,π,Fintype.sum_bool]
example : ¬ (∀ j, (3/4 : ℝ)*π j ≤ push P start j) := by
  intro h; have z := h true; norm_num [push,P,start,π,Fintype.sum_bool] at z
end StationaryFillStoppingMassesTest
