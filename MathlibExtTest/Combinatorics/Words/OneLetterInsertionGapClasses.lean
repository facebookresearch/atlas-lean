/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.OneLetterInsertionGapClasses
public meta import MathlibExt.Combinatorics.Words.OneLetterInsertionGapClasses

open GapInsertion
#guard images false [false,false,true] == [[false,false,false,true],[false,false,true,false]]
#guard put false [false,false,true] 0 == put false [false,false,true] 2
#guard put false [false,false,true] 2 != put false [false,false,true] 3
