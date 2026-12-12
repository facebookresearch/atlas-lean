/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.InequalityMiddleStateAntichainBudget
public meta import CSLibExt.Computability.Automata.InequalityMiddleStateAntichainBudget

open UnequalNFA
example : ∃ s t : Bool → Finset (Fin 2),Recognizes 2 s t := (capacity 2).2 (by decide)
