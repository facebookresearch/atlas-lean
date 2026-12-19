/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FixedCutResidualMemoryWidth
public meta import MathlibExt.Complexity.FixedCutResidualMemoryWidth

open CutMemory
#guard (layer (fun s => s.count true == 1) 1 1).card == 2
#guard (layer (fun _ => true) 3 3).card == 1
#guard (words 3).card == 8
