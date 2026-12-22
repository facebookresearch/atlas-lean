/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ParikhMatchedReturnTollDenominators
public meta import CSLibExt.Computability.Automata.ParikhMatchedReturnTollDenominators

import Mathlib.Tactic
open ReturnPrice
private def tick (q a : Bool) := if a then q else !q
private def toll (q a : Bool) : ℤ := if !q && !a then 1 else 0
private theorem two : (2,0,1) ∈ profiles tick toll false :=
  ⟨[false,false],rfl,rfl,rfl⟩
-- A two-tick return with odd price precludes unscaled integer letter prices.
example : ¬∃ H J : ℤ,∀ x y z,(x,y,z) ∈ profiles tick toll false → z=H*x+J*y := by
  rintro ⟨H,J,law⟩; have e := law _ _ _ two; norm_num at e; omega
