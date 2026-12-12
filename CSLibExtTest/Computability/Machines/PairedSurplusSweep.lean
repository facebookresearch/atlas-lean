/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.PairedSurplusSweep
public meta import CSLibExt.Computability.Machines.PairedSurplusSweep

open PairedSurplus
private def input (w : List (Fin 3)) := w.map some
#guard run 4 (input [1,0,2,1,2]) == (true,6)
#guard run 4 (input [1,0,2,2]) == (false,6)
#guard run 4 (input [0,0,1,2,1]) == (false,6)
#guard run 1 [] == (false,3)
#guard run 1 (input [2,1]) == (true,3)
