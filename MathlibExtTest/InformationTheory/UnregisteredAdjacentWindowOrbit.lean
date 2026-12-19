/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnregisteredAdjacentWindowOrbit
import Mathlib.Tactic

/-! # Independently registered folded word sums

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups consecutive evaluations. Here only their sums survive, independently rotated at the two widths. -/

namespace UnregisteredAdjacentWindowOrbitTest
open MathlibExt.InformationTheory.UnregisteredAdjacentWindowOrbit

example : scan 2 (fun i ↦ ((i%2 : ℕ) : ℝ)*2) 0 = 2 ∧
    scan 1 (fun i ↦ ((i%2 : ℕ) : ℝ)*2) 0 = 0 := by norm_num [scan,Finset.sum_range_succ]

end UnregisteredAdjacentWindowOrbitTest
