/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseTerminalMedianAddresses
public meta import CSLibExt.Computability.Languages.ParseTerminalMedianAddresses

open TerminalMedian
private def T : Finset (List Bool) := {[false],[true,false],[true,true]}
#guard (edges T).card == 4
#guard distance (edges T) [false] [true,false] == 3
#guard distance (edges T) [true] [true,false] == 1
private def bill (x : List Bool) := ∑ t ∈ T,distance (edges T) x t
#guard bill [true] == 4
#guard bill [] == 5
