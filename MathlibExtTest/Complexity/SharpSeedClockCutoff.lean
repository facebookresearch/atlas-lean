/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SharpSeedClockCutoff
public meta import MathlibExt.Complexity.SharpSeedClockCutoff

open SeedClock
#guard cut (fun x : Nat => x) (fun _ => true) 3 false 3
#guard !(cut (fun x : Nat => x) (fun _ => true) 3 false 4)
example := sharp 4 7 2 true
