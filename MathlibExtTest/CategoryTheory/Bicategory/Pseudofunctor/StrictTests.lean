/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Strict
/-!
# Strict pseudofunctor API tests

Minimal compile-time consumers pinning the generic bicategory strict
pseudofunctor API: strictness of the identity pseudofunctor and closure of
strict pseudofunctors under composition, both with generic variables.
Implementation-field behavior (`map_id`, `mapId_eq`, `map_comp`, `mapComp_eq`)
is exercised by the tricategory strict-functor suite, not duplicated here.
-/

namespace CategoryTheory.Pseudofunctor.StrictTests

open CategoryTheory CategoryTheory.Bicategory

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

variable (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (hF : F.IsStrict) (hG : G.IsStrict)

-- Identity pseudofunctor is strict, generically.
example : (Pseudofunctor.id A).IsStrict := isStrict_id

-- Strict pseudofunctors are closed under composition, generically.
example : (F.comp G).IsStrict := IsStrict.comp F G hF hG

end CategoryTheory.Pseudofunctor.StrictTests
