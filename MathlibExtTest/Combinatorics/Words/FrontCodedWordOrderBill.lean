/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.FrontCodedWordOrderBill
public meta import MathlibExt.Combinatorics.Words.FrontCodedWordOrderBill

open FrontBill
#guard prefixes [1,1,2] == { [1],[1,1],[1,1,2] }
