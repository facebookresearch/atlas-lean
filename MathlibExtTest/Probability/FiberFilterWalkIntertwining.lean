/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiberFilterWalkIntertwining
import Mathlib.Tactic

/-! # Fiber laws under observation of a coarse walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan evolves finite walk distributions. The fiber-supported lifting criterion and unnormalized filtering identity here concern a supplied initial family, not strong lumpability for arbitrary initial states. -/

open MathlibExt.Probability.FiberFilterWalkIntertwining Finset
namespace FiberFilterWalkIntertwiningTest
-- Two hidden states share the only label and exchange mass. The uniform initial fiber
-- is preserved; a point initial law is not, despite the trivial coarse observation.
private def P (i j : Bool) : ℝ := if i=j then 0 else 1
example : history P (fun _ ↦ ()) (fun _ ↦ 1/2) [()] true = 1/2 ∧
    history P (fun _ ↦ ()) (fun i ↦ if i then 1 else 0) [()] true = 0 := by
  norm_num [history,observe,P,Fintype.sum_bool]
end FiberFilterWalkIntertwiningTest
