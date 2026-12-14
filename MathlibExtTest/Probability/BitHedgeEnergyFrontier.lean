/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BitHedgeEnergyFrontier
import Mathlib.Tactic

/-! # The fair-bit trading energy required for pathwise coverage

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, variance formula preceding Lemma 3.27, p. 68. Vadhan records the variance formula for a real random variable. The global stake-energy frontier and the stability inequality are local. -/

namespace BitHedgeEnergyFrontierTest
open MathlibExt.Probability.BitHedgeEnergyFrontier

-- Terminal payments in chronological order are 0, 0, 2, 6. At cash three the
-- optimal cover pays 2, 2, 2, 6. Another cover using the same cash pays 0, 2, 2, 8.
private def pay : List Bool → ℝ
  | [true,true] => 6
  | [false,true] => 2
  | _ => 0

private def low : ℕ → List Bool → ℝ
  | 2,[] => 1
  | 1,[true] => 2
  | _,_ => 0

private def rival : ℕ → List Bool → ℝ
  | 2,[] => 2
  | 1,[true] => 3
  | 1,[false] => 1
  | _,_ => 0

example : fair (fun x ↦ max 2 (pay x)) 2 [] = 3 ∧
    covers pay low 2 [] 3 ∧ covers pay rival 2 [] 3 ∧
    energy low 2 [] = 3 ∧ energy rival 2 [] = 9 ∧
    energy (fun k x ↦ rival k x - low k x) 2 [] = 2 := by
  norm_num [fair,covers,energy,pay,low,rival]

end BitHedgeEnergyFrontierTest
