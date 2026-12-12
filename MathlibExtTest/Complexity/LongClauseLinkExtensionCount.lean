/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.LongClauseLinkExtensionCount
public meta import MathlibExt.Complexity.LongClauseLinkExtensionCount

open ClauseLinks
#guard (counts [false,false] false).2 == 0
#guard (counts [false,true] false).2 == 1
#guard (counts [true,true] true).2 == 4
#guard extensions true [true] true == [[false],[true]]
