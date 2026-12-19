/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.StableBitPileMeanOccupancyInverse
public meta import CSLibExt.Algorithms.Lean.Probability.StableBitPileMeanOccupancyInverse

open PileMean
#guard mean (fun i : Fin 3 => if i.val=2 then 1 else 0) 2 == 0
#guard mean (fun i : Fin 3 => if i.val=2 then 1 else 0) 1 == 2
