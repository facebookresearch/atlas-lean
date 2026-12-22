/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UniformLivePrefixLayerTest
public meta import CSLibExt.Computability.Automata.UniformLivePrefixLayerTest

open LayerMenu
private def menu (q : Bool) : Finset Bool := if q then {true} else {true,false}
private def step (_ a : Bool) := a
example : Trace menu step false [true,true] true 2 :=
  .next true (.next true .start (by decide)) (by decide)
example : Trace menu step false [false,true] true 4 :=
  .next true (.next false .start (by decide)) (by decide)
