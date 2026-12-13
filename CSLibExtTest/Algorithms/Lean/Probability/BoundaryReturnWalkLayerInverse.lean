/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.BoundaryReturnWalkLayerInverse
public meta import CSLibExt.Algorithms.Lean.Probability.BoundaryReturnWalkLayerInverse

open ReturnLayer
#guard moments (fun _ => 0) (fun _ => 1) 0 6 == 5
#guard moments (fun _ => 0) (fun h => if h=1 then 0 else 1) 0 6 == 1
