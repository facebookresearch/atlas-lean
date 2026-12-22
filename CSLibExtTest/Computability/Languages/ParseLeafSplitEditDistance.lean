/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseLeafSplitEditDistance
public meta import CSLibExt.Computability.Languages.ParseLeafSplitEditDistance

open ForkEdit
private def leaf : Shape := ⟨∅,by simp⟩
private def twig : Shape := ⟨{[]},by simp⟩
example : Script 1 leaf twig := .next (Or.inl ⟨[],by decide,rfl⟩) (.stop twig)
example : Script 1 twig leaf := .next (Or.inr ⟨[],by decide,rfl⟩) (.stop leaf)
example : IsLeast {k | Script k leaf twig} 1 := (metric leaf twig).1
