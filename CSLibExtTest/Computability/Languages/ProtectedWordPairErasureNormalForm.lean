/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ProtectedWordPairErasureNormalForm
public meta import CSLibExt.Computability.Languages.ProtectedWordPairErasureNormalForm

open BarrierErase
private def a : Bool ⊕ Nat := .inl true
private def b : Bool ⊕ Nat := .inr 0
#guard normal [a,a,b,a,a] == [b]
#guard normal [a,b,a] == [a,b,a]
