/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeBlockOrientationPrices
public meta import CSLibExt.Computability.Machines.TapeBlockOrientationPrices

open TapeOrientation
private def a (x : Fin 3) : Int := if x=2 then 12 else x.val
private def block (x : Fin 3) : Fin 2 := if x=2 then 1 else 0
private def addr := place block (fun i => if i=0 then 0 else 10) (fun i => if i=0 then 5 else 14) a
#guard bill (addr ∅) [(0,2),(2,1)] == 23
#guard bill (addr {0}) [(0,2),(2,1)] == 15
#guard bill (addr {1}) [(0,2),(2,1)] == 23
#guard bill (addr {0,1}) [(0,2),(2,1)] == 15
#guard bill (addr {0}) [(0,1)] == bill (addr ∅) [(0,1)]
