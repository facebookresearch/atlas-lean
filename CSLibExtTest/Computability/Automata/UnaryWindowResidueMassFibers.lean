/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UnaryWindowResidueMassFibers
public meta import CSLibExt.Computability.Automata.UnaryWindowResidueMassFibers

import Mathlib.Tactic
open OrbitMass
private def succ' : Fin 4 → Fin 4 := ![1,0,1,1]
private def b : Fin 4 → ℤ := ![1,0,1,1]
private def a : Fin 4 → ℤ := ![0,1,0,0]
example : ∀ i, window succ' a 2 i=window succ' b 2 i := by decide
example : (∑ i,b i)≠∑ i,a i := by decide
