/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndMonoidal
/-!
# Generic pseudofunctor end-map monoidal clients

Smallest meaningful downstream client for `Pseudofunctor.endMapMonoidal`:
canonical `EndMonoidal` inference and unit/tensor inverse orientations through
the public projection API, on the nontrivial composite pseudofunctor fixture.
The `rfl` pins detect using `mapId`/`mapComp` instead of their inverses or
selecting a noncanonical monoidal structure, without repeating source proofs.

Nonclaims: no new monoidal laws, structures, or coherence results here.
-/

namespace CategoryTheory.Pseudofunctor.EndMonoidalTests

open CategoryTheory Bicategory
open MonoidalCategory

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

variable (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A)

-- Canonical monoidal inference for the composite end-map functor.
example : ((F.comp G).toPrelaxFunctor.mapFunctor a a).Monoidal :=
  inferInstance

-- Canonical `EndMonoidal` tensor is bicategorical composition.
example (X Y : a ⟶ a) : (X ⊗ Y : a ⟶ a) = (X ≫ Y) :=
  rfl

-- Unit inverse orientation through the public projection API.
example : Functor.LaxMonoidal.ε ((F.comp G).toPrelaxFunctor.mapFunctor a a) =
    ((F.comp G).mapId a).inv := by
  rw [show Functor.LaxMonoidal.ε ((F.comp G).toPrelaxFunctor.mapFunctor a a) =
    (endMapCoreMonoidal (F.comp G) a).εIso.hom from rfl,
    endMapCoreMonoidal_εIso_hom]

-- Tensor inverse orientation through the public projection API.
example (X Y : a ⟶ a) :
    Functor.LaxMonoidal.μ ((F.comp G).toPrelaxFunctor.mapFunctor a a) X Y =
    ((F.comp G).mapComp X Y).inv := by
  rw [show Functor.LaxMonoidal.μ ((F.comp G).toPrelaxFunctor.mapFunctor a a) X Y =
    ((endMapCoreMonoidal (F.comp G) a).μIso X Y).hom from rfl,
    endMapCoreMonoidal_μIso_hom]

end CategoryTheory.Pseudofunctor.EndMonoidalTests
