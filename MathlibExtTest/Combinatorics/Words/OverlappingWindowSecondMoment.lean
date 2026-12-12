/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.OverlappingWindowSecondMoment
public meta import MathlibExt.Combinatorics.Words.OverlappingWindowSecondMoment

open WindowPairs
private def D (b : Bool) : Finset (Fin 3) := if b then {1,2} else {0,1}
private def p (b : Bool) (i : Fin 3) := if b then decide (i=1) else decide (i=0)
#guard (active D p (fun i => decide (i=0))).card == 1
private def flat (_ : Bool) (_ : Fin 3) := false
example : (∑ x : Fin 3 → Bool,(active D p x).card*((active D p x).card-1))=0 := by
  rw [pairs]; decide
example : (∑ x : Fin 3 → Bool,(active D flat x).card*((active D flat x).card-1))=2 := by
  rw [pairs]; decide
