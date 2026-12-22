/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TranslatedTapeStencilGrowth
public meta import CSLibExt.Computability.Machines.TranslatedTapeStencilGrowth

open TapeStencil
#guard (touched 2 [-2,0,5]).card == 6
#guard (touched 3 [-2,0,5]).card == 8
#guard (touched 0 [-2,0,5]).card == 0
#guard (touched 13 [-2,0,5]).card == (touched 12 [-2,0,5]).card+1
#guard (touched 5 []).card == 0
example (n : Nat) : (touched n [0,1,4]).card=(touched n [7,10,11]).card :=
  (inverse 0 7 [1,4] [10,11] (by decide) (by decide)).2 (by decide) n
