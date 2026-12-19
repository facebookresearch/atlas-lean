/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.OrderedParseMenuRank
public meta import CSLibExt.Computability.Languages.OrderedParseMenuRank

open ParseRank Menu
private def two := alt (leaf true) (leaf true)
#guard size (pair two two) == 4
example : (select (pair two two) 2).map (yieldOf _) = some [true,true] := rfl
example : select (alt (fail : Menu Bool) two) 2=none := rfl
