/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PairedTraversalUnaryAmbiguity
public meta import CSLibExt.Computability.Languages.PairedTraversalUnaryAmbiguity

open TraversalSide
private def chain : Forest Nat := .node 0 (.node 1 .nil .nil) .nil
#guard pre chain == [0,1]
#guard post chain == [1,0]
#guard unary chain == 1
