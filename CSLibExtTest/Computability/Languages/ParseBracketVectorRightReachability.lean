/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseBracketVectorRightReachability
public meta import CSLibExt.Computability.Languages.ParseBracketVectorRightReachability

open RightBracket
example : Shape id 0 1 := .fork (i:=0) (by decide) (by decide) rfl (.leaf _) (.leaf _)
example : Valid 2 id := by constructor <;> intros <;> simp_all
