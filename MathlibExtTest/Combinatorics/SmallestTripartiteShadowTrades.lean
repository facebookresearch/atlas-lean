/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SmallestTripartiteShadowTrades
import Mathlib.Tactic

/-! # Minimal hidden changes of a three-bank incidence table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan asks about unique neighbors in a bipartite expander. The three-bank marginal experiment and its minimum invisible perturbations are derived here. -/

namespace SmallestTripartiteShadowTradesTest
open MathlibExt.Combinatorics.SmallestTripartiteShadowTrades

example : silent (fun i j k : Bool ↦ if xor i (xor j k) then (-1:ℝ) else 1) := by
  refine ⟨?_,?_,?_⟩ <;> intro i j <;> cases i <;> cases j <;> norm_num [Fintype.sum_bool]

end SmallestTripartiteShadowTradesTest
