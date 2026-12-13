/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnsignedInterpolationTriangleAddresses
import Mathlib.Tactic

/-! # Blind address geometry of interpolation triples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes by polynomial evaluations. This address-calibration model observes only unsigned determinants, not the symbols or pairwise gaps. -/

namespace UnsignedInterpolationTriangleAddressesTest
open MathlibExt.InformationTheory.UnsignedInterpolationTriangleAddresses

example : volume 8 0 1 3=volume 1 2 4 8 := by norm_num [volume]

end UnsignedInterpolationTriangleAddressesTest
