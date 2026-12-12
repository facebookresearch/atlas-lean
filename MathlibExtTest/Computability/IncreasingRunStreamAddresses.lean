/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.IncreasingRunStreamAddresses
public meta import MathlibExt.Computability.IncreasingRunStreamAddresses

open RunAddress
#guard (List.range 10).map (fun i => (locate i).2!=0) ==
  [false,true,false,true,true,false,true,true,true,false]
#guard start 20 == 230
