/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SnapshotBatchOrderConfluence
public meta import CSLibExt.Computability.Machines.SnapshotBatchOrderConfluence

open BatchWrites
#guard run [[(0,false),(0,true)],[(1,false),(0,true)]] (fun _ => false) 0
#guard !(run [[(0,true)],[(0,false)]] (fun _ => true) 0)
