/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OffDiagonalAffineComposites
import Mathlib.Tactic

/-! # Off-diagonal composition probes of affine hash keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan constructs affine hash keys over a finite field. Recovery from ordered compositions rather than individual evaluations is proved here. -/

namespace OffDiagonalAffineCompositesTest
open MathlibExt.Combinatorics.OffDiagonalAffineComposites
example : probe (fun b : Bool ↦ if b then (2:ℚ) else 3)
    (fun b ↦ if b then 1 else 0) true false=(6,1) := by norm_num [probe]
end OffDiagonalAffineCompositesTest
