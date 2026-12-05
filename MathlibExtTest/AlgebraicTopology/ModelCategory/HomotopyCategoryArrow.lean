/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.HomotopyCategory

open CategoryTheory HomotopicalAlgebra

universe u v u' v'

example {C : Type u} [Category.{v} C] [ModelCategory C]
    {H : Type u'} [Category.{v'} H] (L : C ⥤ H)
    [L.IsLocalization (weakEquivalences C)] {X Y : H} (f : X ⟶ Y) :
    ∃ (X' Y' : C) (g : X' ⟶ Y') (eX : L.obj X' ≅ X) (eY : L.obj Y' ≅ Y),
      L.map g ≫ eY.hom = eX.hom ≫ f := by
  let : L.mapArrow.EssSurj := essSurj_mapArrow_of_isLocalization L
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage L.mapArrow (Arrow.mk f)
  refine ⟨a.left, a.right, a.hom,
    (Arrow.leftFunc : Arrow H ⥤ H).mapIso e,
    (Arrow.rightFunc : Arrow H ⥤ H).mapIso e, ?_⟩
  exact e.hom.w.symm
