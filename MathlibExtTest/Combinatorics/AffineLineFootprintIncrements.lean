/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineLineFootprintIncrements
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! # Affine line unions over selected slopes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.8, affine point-line incidences, pp. 124–125; §3.5.2, affine functions, p. 65. Vadhan asks about a point-line incidence graph over a finite field. The marginal footprint formula and simultaneous minimum for selected slopes are proved here. -/

namespace AffineLineFootprintIncrementsTest
open MathlibExt.Combinatorics.AffineLineFootprintIncrements
example : footprint (Finset.univ : Finset (ZMod 3)) (fun s ↦ s^2) = 6 := by decide
end AffineLineFootprintIncrementsTest
