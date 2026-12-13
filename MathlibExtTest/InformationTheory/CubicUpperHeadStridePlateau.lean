/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CubicUpperHeadStridePlateau
import Mathlib.Tactic

/-! # Stride ambiguity of upper-envelope cubic evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, polynomial evaluation codes, p. 139. Vadhan introduces codes built by evaluating polynomials. This real-valued upper-envelope read and its exact stride plateau are derived here. -/

namespace CubicUpperHeadStridePlateauTest
open MathlibExt.InformationTheory.CubicUpperHeadStridePlateau

example : upper 0 (-3) 0 1 (1/2)=11/8 ∧ upper 0 (-3) 0 4 (1/2)= -11/8 := by
  norm_num [upper]

end CubicUpperHeadStridePlateauTest
