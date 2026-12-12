/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseSpanScoreRotationKernel
public meta import CSLibExt.Computability.Languages.ParseSpanScoreRotationKernel

open SpanToll
private def toll (a b : Nat) : Int := if a=0 ∧ b=2 then 1 else 0
example : cost toll (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2))=1 := by decide
example : cost toll (.fork (.leaf 0) (.fork (.leaf 1) (.leaf 2)))=0 := by decide
