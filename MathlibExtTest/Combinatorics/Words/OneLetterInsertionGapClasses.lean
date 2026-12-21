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
#guard [false,false,true].insertIdx 0 false == [false,false,true].insertIdx 2 false
#guard [false,false,true].insertIdx 2 false != [false,false,true].insertIdx 3 false
