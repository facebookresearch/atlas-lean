/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OrderedTicketCdfRounding
public meta import MathlibExt.Complexity.OrderedTicketCdfRounding

open RoundedCuts
#guard [0,1,2,3,4,5,6].map (cut 4) == [0,0,1,1,1,1,2]
#guard (List.range 4).map (tickets 2 id) == [1,0,1,0]
