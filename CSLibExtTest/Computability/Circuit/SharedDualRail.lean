/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.SharedDualRail
public meta import CSLibExt.Computability.Circuit.SharedDualRail

open DualRail
#guard twins (.neg 3) == [.wire 7,.wire 6]
#guard twins (.all [1,1,2]) == [.all [2,2,4],.any [3,3,5]]
#guard twins (.any []) == [.any [],.all []]
example := compile_layers [[.neg 0,.any [1,1]],[.all [0,1]]] [true,false]
