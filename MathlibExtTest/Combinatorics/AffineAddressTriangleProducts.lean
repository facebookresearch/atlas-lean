/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineAddressTriangleProducts
import Mathlib.Tactic

/-! # Three product readings from an affine address map

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan recovers affine coefficients from two named outputs. The product-only measurements and the exact ambiguity are proved here. -/

namespace AffineAddressTriangleProductsTest
open MathlibExt.Combinatorics.AffineAddressTriangleProducts
example : address (2:ℚ) 6 (3/4) = 5 := by norm_num [address]
end AffineAddressTriangleProductsTest
