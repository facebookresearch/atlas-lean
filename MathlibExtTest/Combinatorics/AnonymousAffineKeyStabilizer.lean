/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnonymousAffineKeyStabilizer
import Mathlib.Tactic

/-! # Affine hash identification without address labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan analyzes affine maps using labelled evaluations. Here the unordered image observation, stabilizer and moment certificate are proved separately. -/

open MathlibExt.Combinatorics.AnonymousAffineKeyStabilizer
namespace AnonymousAffineKeyStabilizerTest
-- Reflection with the right translation swaps these two keys without changing the set of addresses.
example : addresses ({0,1} : Finset ℚ) (-1) 1=addresses {0,1} 1 0 := by
  ext x; simp [addresses]; tauto
end AnonymousAffineKeyStabilizerTest
