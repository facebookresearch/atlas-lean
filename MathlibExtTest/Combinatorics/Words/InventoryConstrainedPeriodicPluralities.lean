/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.InventoryConstrainedPeriodicPluralities
public meta import MathlibExt.Combinatorics.Words.InventoryConstrainedPeriodicPluralities

open PeriodQuota
private def repeated (_ : Fin 2) (_ : Bool) := false
#guard cost repeated (fun _ => false) == 0
#guard cost repeated id == 2
#guard score repeated true false == 2
