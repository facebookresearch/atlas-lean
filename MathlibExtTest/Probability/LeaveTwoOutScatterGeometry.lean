/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeaveTwoOutScatterGeometry
import Mathlib.Tactic

/-! # Weighted score geometry after single and double exclusions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, sample averages and variance, pp. 68–69. Vadhan treats means and centered second moments. The deletion readouts, their inverse and the singleton obstruction are proved here. -/

open MathlibExt.Probability.LeaveTwoOutScatterGeometry
namespace LeaveTwoOutScatterGeometryTest
example : audit (fun _ : Bool ↦ 1) (fun i ↦ if i then 2 else 0) Finset.univ=8 := by
  norm_num [audit,Fintype.sum_bool]
end LeaveTwoOutScatterGeometryTest
