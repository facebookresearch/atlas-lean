/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GreedyDisjointSwapRepair
import Mathlib.Tactic

/-! # One-round adjacent swaps in binary repair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative distance by disagreement of coordinates. The disjoint-swap repair model and its exact optimum are proved here. -/

namespace GreedyDisjointSwapRepairTest
open MathlibExt.InformationTheory.GreedyDisjointSwapRepair
example : saving [(false,true),(true,false),(false,true)]=1 ∧
    bill [(false,true),(true,false),(false,true)] 2 := by
  constructor
  · decide
  · exact Or.inr ⟨1,rfl,rfl⟩
end GreedyDisjointSwapRepairTest
