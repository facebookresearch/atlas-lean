/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedSeedBiasTransport
import Mathlib.Tactic

/-! # Optimal pairing for partial seed disclosure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.1, Definition 6.16, p. 178; §6.1.1, Lemma 6.3(7), p. 169. Vadhan defines strong extraction with the full seed visible. The partial-disclosure matching problem and exact grid-bias error are derived here. -/

open MathlibExt.Probability.PairedSeedBiasTransport Finset
namespace PairedSeedBiasTransportTest
-- With grid height four, first-class numerators (0,2,4) and complementary second-class
-- numerators (1,2,3) have minimal total cost two. Reversing the pairing costs six.
private def a : Fin 3 → ℕ := ![0,2,4]
private def b : Fin 3 → ℕ := ![1,2,3]
example : (∑ i, cost (a i) (b i)) = 2 ∧ (∑ i, cost (a i) (b (Equiv.swap 0 2 i))) = 6 := by
  decide +kernel
example : |((0:ℝ)/4+(1-(1:ℝ)/4))/2-1/2| = 1/8 := by norm_num
end PairedSeedBiasTransportTest
