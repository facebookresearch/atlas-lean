/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.CorrelatedSeedProbeOrderCost
public meta import MathlibExt.Complexity.CorrelatedSeedProbeOrderCost

open SeedOrder
private def ok (a : Bool) (i : Fin 3) := if a then decide (i.val<2) else decide (i.val>0)
#guard bill ok (fun _ => 1) Finset.univ [true,false] == 4
#guard best ok (fun _ => 1) 2 Finset.univ Finset.univ == 4
private def table (p : Fin 3) (i : Fin 3) := if p=0 then decide (i<2) else if p=1 then
  decide (i<2) else decide (i=2)
#guard bill table (fun _ => 1) Finset.univ [0,2,1] < bill table (fun _ => 1) Finset.univ [0,1,2]
