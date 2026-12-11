/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ComaximalEvaluationIdeals

open MetaMathlibExt Polynomial

-- A composite modulus also works, for instance on evaluating at a Gaussian integer.
example {R : Type*} [CommRing R] (a : R) (f g : ℤ[X])
    (H : IsCoprime (f.map (Int.castRingHom (ZMod 6))) (g.map (Int.castRingHom (ZMod 6)))) :
    Ideal.span {(6:R),aeval a f} ⊔ Ideal.span {(6:R),aeval a g} = ⊤ :=
  coprime_reductions_comaximal_evaluation_ideals (R := R) 6 f g a H
