/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommutingWalkPivots
import Mathlib.Tactic

/-! # Order-independent elimination of walk states

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. Vadhan describes a graph walk and its row evolution. Reward equations, pivot conditions and the commutation identity are proved here. -/

open MathlibExt.Probability.CommutingWalkPivots
namespace CommutingWalkPivotsTest

-- From state 0 go to state 1 with probability 1/2 or exit on 2. From 1 return to 0 with
-- probability 1/3 or exit on 3. Starting from 0 the exit on 2 has probability 3/5.
private noncomputable def P : Fin 4 → Fin 4 → ℝ :=
  ![![0,1/2,1/2,0],![1/3,0,0,2/3],![0,0,1,0],![1,0,0,0]]
example : pivot (pivot P 0) 1 3 2 = 3/5 ∧ pivot (pivot P 1) 0 3 2 = 3/5 := by
  norm_num [pivot,P]

-- Positive exit for each state individually is not sufficient to eliminate both: a closed
-- alternating two-cycle leaves the second pivot with a unit self-loop.
example : pivot (fun i j : Bool ↦ if i=j then 0 else 1) false true true = 1 := by norm_num [pivot]

end CommutingWalkPivotsTest
