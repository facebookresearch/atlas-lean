/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.FixedBlockOffsetAmbiguityPumping
public meta import MathlibExt.Combinatorics.Words.FixedBlockOffsetAmbiguityPumping

open BlockPhase
#guard splice (w:=3) 1 (fun i => i.val) (fun i => 10+i.val) 2 == 10
