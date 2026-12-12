/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TruncatedFactorSpectrumBoundary
public meta import MathlibExt.Combinatorics.Words.TruncatedFactorSpectrumBoundary

open FactorDeck
#guard hits [true,true] [true,true,true] == 2
#guard hits ([] : List Bool) [true,false] == 3
#guard hits [true,false] [false,true] == 0
private def u := [false,true,false]
private def v := [true,false,true]
#guard hits [false,true] u == hits [false,true] v
#guard hits [true,false] u == hits [true,false] v
#guard hits [false] u != hits [false] v
