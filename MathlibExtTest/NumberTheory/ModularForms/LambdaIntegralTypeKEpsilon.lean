/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaIntegralTypeKEpsilon

open MetaMathlibExt.DeligneSerre67

-- The zero form is `λ`-integral of every type.
example (O : Subring ℂ) (ε : DirichletCharacter ℂ 5) :
    (0 : ModularForm _ 1) ∈ lambdaIntegral O 5 1 ε :=
  (lambdaIntegral O 5 1 ε).zero_mem
