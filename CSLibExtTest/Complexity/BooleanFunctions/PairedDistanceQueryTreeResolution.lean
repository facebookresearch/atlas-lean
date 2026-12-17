/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PairedDistanceQueryTreeResolution
public meta import CSLibExt.Complexity.BooleanFunctions.PairedDistanceQueryTreeResolution

open TreeRead
-- The star is represented by its three singleton leaf cuts.
#guard dist (fun (e : Fin 3) (i : Fin 4) => i.val==e.val) (fun _ => 2) 0 1 == 4
#guard dist (fun (e : Fin 3) (i : Fin 4) => i.val==e.val) (fun _ => 2) 0 3 == 2
private def offset (x a b : Fin 4) :=
  let d := dist (fun (e : Fin 3) (i : Fin 4) => i.val==e.val) (fun _ => 2)
  d x a-d x b
#guard offset 0 1 2 == offset 3 1 2 && offset 0 0 2 != offset 3 0 2
