/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.OrderedLeafDepthParser
public meta import CSLibExt.Computability.Languages.OrderedLeafDepthParser

open LeafDepthParser
#guard readOne 3 0 [1,2,2,7] == some (.node () .nil (.node () .nil .nil),[7])
#guard readOne 3 0 [2,1,2] == none
#guard readOne 1 0 [0] == some (.nil,[])
