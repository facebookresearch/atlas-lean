/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaAdicReduction

open MetaMathlibExt.DeligneSerre67

-- `toIntegralGL` maps back to the given matrix.
example {E : Type} [Field E] (OE : Subring E) (A : GL (Fin 2) E)
    (hA : A ∈ MetaMathlibExt.StableLattice.integralGL OE) :
    ((toIntegralGL OE A hA : GL (Fin 2) OE) : Matrix (Fin 2) (Fin 2) OE).map OE.subtype = A :=
  toIntegralGL_map OE A hA
