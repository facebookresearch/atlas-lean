/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BoundedBracketResidualCount
public meta import CSLibExt.Computability.Languages.BoundedBracketResidualCount

open CapBracket
#guard (inventory Bool 2).card == 7
#guard (checker Bool 1).eval [(true,true),(false,false)] == none
#guard (checker Bool 1).eval [(true,true),(true,false)] == some []
#guard (checker Bool 0).eval [] == some []
#guard (checker Bool 0).eval [(true,true)] == none
#guard (checker Bool 2).eval [(false,true),(true,true),(true,false),(false,false)] == some []
#guard (checker Bool 2).eval [(true,true),(false,true),(true,false),(false,false)] == none
