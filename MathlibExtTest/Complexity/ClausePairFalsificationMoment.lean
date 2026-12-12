/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ClausePairFalsificationMoment
public meta import MathlibExt.Complexity.ClausePairFalsificationMoment

open ClauseMoment
private def left : Bool → Option Bool := fun v => if v then some false else none
#guard pairCount left left == 2
#guard pairCount left (fun _ => some true) == 0
#guard pairCount (fun _ : Bool => none) (fun _ => none) == 4
