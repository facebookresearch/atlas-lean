/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.LetterBlockBillPairInversion
public meta import MathlibExt.Combinatorics.Words.LetterBlockBillPairInversion

open BlockBill
#guard pairs false true [false,true,false,true] == 3
#guard pairs true false [false,true,false,true] == 1
