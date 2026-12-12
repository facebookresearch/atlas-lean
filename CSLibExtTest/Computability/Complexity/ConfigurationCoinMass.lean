/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ConfigurationCoinMass
public meta import CSLibExt.Computability.Complexity.ConfigurationCoinMass

open CoinMass
private def step (q b : Bool) := q || b
#guard propagate step 3 (fun q => if q then 0 else 1) true == 7
#guard propagate step 3 (fun q => if q then 0 else 1) false == 1
#guard propagate (fun q (_ : Bool) => q) 5 (fun _ : Unit => 2) () == 64
