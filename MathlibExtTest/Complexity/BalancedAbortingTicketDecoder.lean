/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BalancedAbortingTicketDecoder
public meta import MathlibExt.Complexity.BalancedAbortingTicketDecoder

open TicketAbort
example : EqualTable (Finset.univ : Finset (Fin 3)) (fun b : Bool => if b then {0} else {1}) 1 := by
  constructor
  · intro b; cases b <;> simp
  · intro i j ne; cases i <;> cases j <;> simp_all
