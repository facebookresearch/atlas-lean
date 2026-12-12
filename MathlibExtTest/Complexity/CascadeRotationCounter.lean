/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.CascadeRotationCounter
public meta import MathlibExt.Complexity.CascadeRotationCounter

open CascadeCount
#guard run [(1,0),(2,0)] 5 == (0,[(1,1),(2,2)])
#guard run [(1,1),(2,2)] 1 == (1,[(1,0),(2,0)])
#guard (run (List.replicate 12 (49,0)) (50^12-1)).1 == 0
#guard (run (List.replicate 12 (49,0)) (50^12)).1 == 1
