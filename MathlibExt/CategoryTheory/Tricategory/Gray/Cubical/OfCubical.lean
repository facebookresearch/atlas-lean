/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Associativity

/-!
# The full cartesian pseudofunctor of a cubical functor

Gurski Proposition 5.2.2. Both strict axis functors and the positive mixed
interchanger determine the full pseudofunctor on the cartesian product.
Its constraints retain the given comparison Isos and all five native laws.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : CubicalData A B C obj)

/-- The complete oplax construction, from the original cubical axioms. -/
def productOplax (hF : IsCubical F) : OplaxFunctor (A × B) C where
  toPrelaxFunctor := F.productPrelax
  mapId p := (F.productMapId p).hom
  mapComp f g := (F.productMapComp f g).hom
  mapComp_naturality_left := fun {_ _ _} {_ _} η g =>
    F.productMapComp_whisker_right η g hF
  mapComp_naturality_right := fun {_ _ _} f {_ _} η =>
    F.productMapComp_whisker_left f η hF
  map₂_associator := fun {_ _ _ _} f g h =>
    (F.productMapComp_associativity f g h hF).symm
  map₂_leftUnitor := fun {_ _} f => F.productMap₂_left_unitor f hF
  map₂_rightUnitor := fun {_ _} f => F.productMap₂_right_unitor f hF

/-- The original unit and composite Isos give the full pseudo core. -/
def productPseudoCore (hF : IsCubical F) : (F.productOplax hF).PseudoCore where
  mapIdIso p := F.productMapId p
  mapCompIso f g := F.productMapComp f g
  mapIdIso_hom := by intro p; rfl
  mapCompIso_hom := by intro p q r f g; rfl

/-- The full product pseudofunctor with its original chosen cubical data. -/
def productPseudofunctor (hF : IsCubical F) : (A × B) ⥤ᵖ C :=
  Pseudofunctor.mkOfOplax (F.productOplax hF) (F.productPseudoCore hF)

/-- The object map is the original common axis object map. -/
theorem productPseudofunctor_obj (hF : IsCubical F) (p : A × B) :
    (F.productPseudofunctor hF).obj p = obj p.1 p.2 := rfl

/-- The one-cell map retains the source's second-variable-first order. -/
theorem productPseudofunctor_map (hF : IsCubical F) {p q : A × B} (f : p ⟶ q) :
    (F.productPseudofunctor hF).map f =
      (F.right p.1).map f.2 ≫ (F.left q.2).map f.1 := rfl

/-- The full two-cell action retains both original axis maps. -/
theorem productPseudofunctor_map₂ (hF : IsCubical F) {p q : A × B}
    {f g : p ⟶ q} (α : f ⟶ g) :
    (F.productPseudofunctor hF).map₂ α = F.productMap₂ α := rfl

/-- The chosen normal unit Iso is preserved as a whole. -/
theorem productPseudofunctor_mapId (hF : IsCubical F) (p : A × B) :
    (F.productPseudofunctor hF).mapId p = F.productMapId p := rfl

/-- The complete composite comparison preserves the given positive interchanger. -/
theorem productPseudofunctor_mapComp (hF : IsCubical F) {p q r : A × B}
    (f : p ⟶ q) (g : q ⟶ r) :
    (F.productPseudofunctor hF).mapComp f g = F.productMapComp f g := rfl

end CategoryTheory.Gray.CubicalData

namespace CategoryTheory.Gray.CubicalFunctor

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C}

/-- A cubical functor supplies the full original product pseudofunctor. -/
def toPseudofunctor (F : CubicalFunctor (A := A) (B := B) (C := C) obj) :
    (A × B) ⥤ᵖ C :=
  F.toCubicalData.productPseudofunctor F.isCubical

end CategoryTheory.Gray.CubicalFunctor
