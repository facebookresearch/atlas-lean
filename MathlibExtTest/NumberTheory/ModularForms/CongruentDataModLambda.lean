/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CongruentDataModLambda

open MetaMathlibExt.DeligneSerre67

-- An inclusion of local subrings respecting maximal ideals is a local homomorphism.
example (O O' : Subring ℂ) [IsLocalRing O] [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) :
    IsLocalHom (Subring.inclusion hO) :=
  isLocalHom_inclusion hO hm
