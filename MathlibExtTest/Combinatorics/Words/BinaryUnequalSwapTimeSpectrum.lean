/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BinaryUnequalSwapTimeSpectrum
public meta import MathlibExt.Combinatorics.Words.BinaryUnequalSwapTimeSpectrum

open SwapClock
#guard inv [true,true,false,false] == 4
example : Steps 1 [true,false] [false,true] := ⟨_,⟨[],true,[],rfl,rfl⟩,rfl⟩
