/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PartialParseSpanConsensusMedians
public meta import CSLibExt.Computability.Languages.PartialParseSpanConsensusMedians

open BracketVote
example : Cross (1,4) (2,5) := Or.inl (by decide)
example : Consistent {(0,4),(1,3)} := by
  intro u um v vm; simp at um vm
  rcases um with rfl|rfl <;> rcases vm with rfl|rfl <;> unfold Cross <;> decide
