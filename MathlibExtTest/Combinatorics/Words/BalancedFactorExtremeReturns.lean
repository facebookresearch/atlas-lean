/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BalancedFactorExtremeReturns
public meta import MathlibExt.Combinatorics.Words.BalancedFactorExtremeReturns

open EqualReturns
#guard (extremes [false,true,false,true,true] 0).2.val == 4
#guard (extremes [false,false] 1).1.val == 1
#guard height [true,false,false,true] == 0
