/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoBurstBudgetObstruction
import Mathlib.Tactic

/-! # Rectangular obstructions for two burst inventories

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan describes worst-case corruptions and relative Hamming distance.
The two-width coverage certificate is local. -/

namespace TwoBurstBudgetObstructionTest
open MathlibExt.InformationTheory.TwoBurstBudgetObstruction Finset

example : ¬ fits 1 4 2 1 {0,2,4,10,12,14} := by
  apply (witness {0,2,4,10,12,14} 1 4 2 1).1.2
  refine ⟨fun i j ↦ 2*i+10*j,?_,?_,?_⟩
  · intro i hi j hj; interval_cases i <;> interval_cases j <;> decide
  · intro i hi j hj k hk l hl ik jl; dsimp; omega
  · intro i hi j hj k hk l hl ik jl; dsimp; omega

end TwoBurstBudgetObstructionTest
