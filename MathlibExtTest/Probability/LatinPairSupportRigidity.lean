/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LatinPairSupportRigidity
import Mathlib.Tactic

/-! # Support rigidity for two independent Latin readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, Theorem 6.18, p. 179. Vadhan relates hashing to a seed and an extracted output. The active-alphabet and mass constraints for the reversible Latin pair are local. -/

namespace LatinPairSupportRigidityTest
open Finset

-- Four equally weighted inputs on {0,1} squared, read by sum and difference modulo three.
-- Both output alphabets have size three, but a missing cross-cell breaks independence.
private def count (u v : Fin 3) : ℕ := ∑ i : Fin 2, ∑ j : Fin 2,
  if ((i.val+j.val)%3 = u.val ∧ (3+i.val-j.val)%3 = v.val) then 1 else 0

example : count 0 0 * count 1 1 ≠ count 0 1 * count 1 0 := by decide

end LatinPairSupportRigidityTest
