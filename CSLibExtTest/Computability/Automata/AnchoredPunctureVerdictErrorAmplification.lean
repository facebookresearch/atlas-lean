/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.AnchoredPunctureVerdictErrorAmplification
public meta import CSLibExt.Computability.Automata.AnchoredPunctureVerdictErrorAmplification

import Mathlib.Tactic
open Puncture
example : radius 0 2 = 7/3 := by norm_num [radius]
-- One joint readout attains the constants at both extremes of a single two-bit panel.
example : ∃ f, (∀ w : List Bool,w.length=2 → |del f (false::w)|≤1) ∧
    |f [true,true]|=7/3 ∧ |f [false,false]|=1/3 := by
  obtain ⟨f,ok,e⟩ := (sharp 2).2
  refine ⟨f,ok,?_,?_⟩
  · convert e 0 2 rfl using 1 <;> norm_num [radius]
  · convert e 2 0 rfl using 1 <;> norm_num [radius]
