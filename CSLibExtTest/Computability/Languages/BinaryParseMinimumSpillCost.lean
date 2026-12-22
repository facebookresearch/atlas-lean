/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BinaryParseMinimumSpillCost
public meta import CSLibExt.Computability.Languages.BinaryParseMinimumSpillCost

open ParseSpill FreeMagma
private def two : FreeMagma Unit := .mul (.of ()) (.of ())
#guard threshold (.mul two two) == 2
#guard best (fun _ => 1) (.mul two two) 1 == 1
#guard best (fun _ => 1) (.mul two two) 0 == 3
private def nodePrice : FreeMagma Unit → Nat | .of _ => 2 | .mul _ _ => 7
#guard best nodePrice (.mul two two) 0 == 11
#guard best nodePrice (.mul two two) 1 == 2
#guard best nodePrice (.mul two two) 2 == 0
