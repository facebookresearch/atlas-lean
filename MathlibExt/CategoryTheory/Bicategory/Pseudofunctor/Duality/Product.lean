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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Bridges
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Compatibility of `Pseudofunctor.co` / `coop` with composition and products

This leaf provides the minimal general duality bridge needed to reuse an
augmented pseudofunctor theorem on the coaugmented side.

Main results:

* `Pseudofunctor.co_comp` and `coop_comp`: `co` / `coop` commutes with
  pseudofunctor composition.

* `Pseudofunctor.co_prodMap` and `coop_prodMap`: `co` / `coop` commutes with
  `Pseudofunctor.prodMap`, using the definitional product bridge `co_prod` /
  `coop_prod`.

All equalities are definitional (`rfl`) after unfolding `Co` / `Coop`
reducibles; the `co_prod` / `coop_prod` bridges are `rfl` and witness that the
product bicategory instances coincide with the `Co` / `Coop` of a product.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

namespace Pseudofunctor

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

section Comp

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- `co` commutes with pseudofunctor composition. -/
@[simp]
theorem co_comp (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (F.comp G).co = F.co.comp G.co :=
  rfl

/-- `coop` commutes with pseudofunctor composition. -/
@[simp]
theorem coop_comp (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (F.comp G).coop = F.coop.comp G.coop :=
  rfl

end Comp

universe w₄ v₄ u₄

section ProdMap

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {A' : Type u₂} [Bicategory.{w₂, v₂} A']
  {B : Type u₃} [Bicategory.{w₃, v₃} B]
  {B' : Type u₄} [Bicategory.{w₄, v₄} B']

/-- `co` commutes with `Pseudofunctor.prodMap`.

The product bicategory instances for `Co _ × Co _` and `Co (_ × _)`
coincide by `co_prod` (`rfl`), so both sides have definitionally equal
types and data. This is the bridge used by the duality facade to transport
augmented results. -/
@[simp]
theorem co_prodMap (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B') :
    (Pseudofunctor.prodMap F G).co = Pseudofunctor.prodMap F.co G.co :=
  rfl

/-- `coop` commutes with `Pseudofunctor.prodMap`.

Uses the definitional bridge `coop_prod`. -/
@[simp]
theorem coop_prodMap (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B') :
    (Pseudofunctor.prodMap F G).coop = Pseudofunctor.prodMap F.coop G.coop :=
  rfl

end ProdMap

end Pseudofunctor

end CategoryTheory
