/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.QuadraticAddressCollisionAxes
import Mathlib.Tactic

/-! # Collision-only observations of quadratic address tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.5, polynomial hash families, pp. 72–73; §3.5.3, address collisions, pp. 66–67. Vadhan discusses polynomial families and address collisions. The axis classification and the triple-collision calibration are proved here. -/

open MathlibExt.Combinatorics.QuadraticAddressCollisionAxes
namespace QuadraticAddressCollisionAxesTest
example : readout (1/8) (fun _ : Fin 3 ↦ 1/4) 2=3/8 := by norm_num [readout]
end QuadraticAddressCollisionAxesTest
