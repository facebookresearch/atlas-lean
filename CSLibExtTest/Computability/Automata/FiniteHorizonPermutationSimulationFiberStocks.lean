/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.FiniteHorizonPermutationSimulationFiberStocks
public meta import CSLibExt.Computability.Automata.FiniteHorizonPermutationSimulationFiberStocks

import Mathlib.Tactic
open ReversibleStock

private def reset (a _ : Bool) := a
example : stock reset 3 false = 8 ∧ stock reset 3 true = 8 := by decide +kernel
