/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BinaryAntimirrorHalves
public meta import MathlibExt.Combinatorics.Words.BinaryAntimirrorHalves

open AntiMirror
#guard flipRev [false,false,true,true] == [false,false,true,true]
#guard !((halves 2).map complete).contains [true,false,false,true]
#guard (halves 0).map complete == [[]]
