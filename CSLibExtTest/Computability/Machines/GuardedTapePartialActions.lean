/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.GuardedTapePartialActions
public meta import CSLibExt.Computability.Machines.GuardedTapePartialActions

open GuardTape
#guard row [(0,false,true),(0,true,true)] 0 == .only true true
#guard row [(0,true,false),(0,false,true)] 0 == .dead
#guard row [(0,true,false),(0,false,false)] 0 == .put false
private def a : List (Fin 2 × Bool × Bool) := [(0,false,true)]
private def b : List (Fin 2 × Bool × Bool) := [(0,false,true),(0,true,true)]
example : ∀ x,run a x=run b x := (canonical a b).2.1.2 (by decide)
#guard (normal ([(0,true,false),(0,false,true)] : List (Fin 2 × Bool × Bool))).isNone
