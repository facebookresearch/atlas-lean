/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationModLambda

open MetaMathlibExt.DeligneSerre67

-- `ε(p) p^(k-1)` lies in a subring containing the values of `ε`.
example (O : Subring ℂ) (ε : DirichletCharacter ℂ 4) (hε : ∀ d, ε d ∈ O) :
    ε (3 : ZMod 4) * (3 : ℂ) ^ (2 - 1) ∈ O := by
  simpa using mem_e (k := 2) hε 3
