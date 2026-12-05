/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.ModelCategory.HomotopyCategory

/-!
# Left homotopy classes and the original localization maps

The fundamental lemma supplies the complete equivalence for a cofibrant source
and a fibrant target. Its value on each representative is the original localization
map. This exposes the same comparison used by the ordinary Quillen Hom functions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe v v' u u'

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The fundamental lemma, with every original representative map retained. -/
noncomputable def leftHomotopyClassEquivOfIsLocalization
    {H : Type u'} [Category.{v'} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y : C} [IsCofibrant X] [IsFibrant Y] :
    LeftHomotopyClass X Y ≃ (L.obj X ⟶ L.obj Y) :=
  Equiv.ofBijective (leftHomotopyClassToHom L)
    (bijective_leftHomotopyClassToHom L X Y)

/-- The equivalence sends an actual homotopy representative to its original image. -/
@[simp]
lemma leftHomotopyClassEquivOfIsLocalization_mk
    {H : Type u'} [Category.{v'} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y : C} [IsCofibrant X] [IsFibrant Y] (f : X ⟶ Y) :
    leftHomotopyClassEquivOfIsLocalization L (.mk f) = L.map f :=
  leftHomotopyClassToHom_mk L f

end HomotopicalAlgebra
