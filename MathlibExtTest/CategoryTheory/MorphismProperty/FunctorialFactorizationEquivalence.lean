/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.MorphismProperty.FunctorialFactorizationEquivalence

set_option autoImplicit false

universe vC vD uC uD

open CategoryTheory MorphismProperty

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {W₁ W₂ : MorphismProperty D} [W₁.RespectsIso] [W₂.RespectsIso]

example (e : C ≌ D) [HasFunctorialFactorization W₁ W₂] :
    HasFunctorialFactorization (W₁.inverseImage e.functor) (W₂.inverseImage e.functor) :=
  (hasFunctorialFactorization_inverseImage_iff e).mpr inferInstance

example (e : C ≌ D)
    [HasFunctorialFactorization (W₁.inverseImage e.functor) (W₂.inverseImage e.functor)] :
    HasFunctorialFactorization W₁ W₂ :=
  (hasFunctorialFactorization_inverseImage_iff e).mp inferInstance

example (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D) (f : Arrow C) :
    (data.ofEquivalence e).i.app f ≫ (data.ofEquivalence e).p.app f = f.hom :=
  (data.ofEquivalence e).fac_app
