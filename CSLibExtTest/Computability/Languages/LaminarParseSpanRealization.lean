/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.LaminarParseSpanRealization
public meta import CSLibExt.Computability.Languages.LaminarParseSpanRealization

open SpanDemand
example : ¬Compatible (0,2) (1,3) := by unfold Compatible; decide
example : Compatible (0,2) (2,5) := by unfold Compatible; decide
example : Layout 1 3 (insert (1,3) ({(1,2)} ∪ {(2,3)})) := .fork (.leaf 1) (.leaf 2)
