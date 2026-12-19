/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.AffineStateLabelPrimeFibers
public meta import CSLibExt.Computability.Automata.AffineStateLabelPrimeFibers

open PrimeLabel
-- Two affine loops require x = 2x+1 and x = 2x+4: compatible at three, not five.
example : Fits (fun _ : Bool => ()) (fun _ => ()) (fun _ => 2) (fun b => if b then 4 else 1)
    (fun _ => (2 : ZMod 3)) := by intro b; cases b <;> decide

example : ¬∃ x : ZMod 5, x=2*x+1 ∧ x=2*x+4 := by decide
