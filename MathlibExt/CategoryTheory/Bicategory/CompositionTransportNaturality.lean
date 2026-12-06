/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransport
import Mathlib.CategoryTheory.Products.Associator
import MathlibExt.CategoryTheory.Equivalence.CompositionChoicePasting

/-!
# Actual associator naturality under binary composition transport

The supplied binary comparison is natural. Its nested charts therefore
compare the transported associator with the original natural associator.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]

/-- Original associativity as an actual natural Iso on all three Hom inputs. -/
def originalAssociator (a b c d : B) :
    (original a b c).prod (𝟭 (c ⟶ d)) ⋙ original a c d ≅
      CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ d) ⋙
        (𝟭 (a ⟶ b)).prod (original b c d) ⋙ original a b d :=
  NatIso.ofComponents (fun f => α_ f.1.1 f.1.2 f.2) (by
    intro f g η
    dsimp only [Functor.comp_map, Functor.prod_map, Functor.id_map, Functor.comp_obj,
      Functor.prod_obj, Functor.id_obj, original, CategoryTheory.prod.associator_obj,
      CategoryTheory.prod.associator_map]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right, associator_naturality_middle_assoc,
      associator_naturality_left_assoc])

namespace Obj
variable (d : Data (B := B))

/-- The same binary comparisons give a natural left iteration chart. -/
def leftIterationChart (a b c e : Obj d) :
    (original a.value b.value c.value).prod (𝟭 (c ⟶ e)) ⋙ original a.value c.value e.value ≅
      (d.composition a.value b.value c.value).prod (𝟭 (c ⟶ e)) ⋙ d.composition a.value c.value e.value :=
  CategoryTheory.CompositionChoicePasting.paste
    (NatIso.prod (d.comparison a.value b.value c.value) (Iso.refl (𝟭 (c ⟶ e))))
    (d.comparison a.value c.value e.value)

/-- The same binary comparisons give a natural right iteration chart. -/
def rightIterationChart (a b c e : Obj d) :
    CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e) ⋙
      (𝟭 (a ⟶ b)).prod (original b.value c.value e.value) ⋙ original a.value b.value e.value ≅
    CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e) ⋙
      (𝟭 (a ⟶ b)).prod (d.composition b.value c.value e.value) ⋙ d.composition a.value b.value e.value :=
  Functor.isoWhiskerLeft (CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e))
    (CategoryTheory.CompositionChoicePasting.paste
      (NatIso.prod (Iso.refl (𝟭 (a ⟶ b))) (d.comparison b.value c.value e.value))
      (d.comparison a.value b.value e.value))

/-- The transported associator is an actual natural Iso on the original three Hom inputs. -/
def associatorNatIso (a b c e : Obj d) :
    (d.composition a.value b.value c.value).prod (𝟭 (c ⟶ e)) ⋙ d.composition a.value c.value e.value ≅
    CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e) ⋙
      (𝟭 (a ⟶ b)).prod (d.composition b.value c.value e.value) ⋙ d.composition a.value b.value e.value :=
  (leftIterationChart d a b c e).symm ≪≫ originalAssociator a.value b.value c.value e.value ≪≫
    rightIterationChart d a b c e

/-- The whole natural left chart has exactly the original chosen binary components. -/
theorem leftIterationChart_app (a b c e : Obj d) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (leftIterationChart d a b c e).app ((f,g),h) = leftChart d f g h := by
  apply Iso.ext
  change (CategoryTheory.CompositionChoicePasting.paste
    (NatIso.prod (d.comparison a.value b.value c.value) (Iso.refl (𝟭 (c ⟶ e))))
    (d.comparison a.value c.value e.value)).hom.app ((f,g),h) = (leftChart d f g h).hom
  rw [CategoryTheory.CompositionChoicePasting.paste_hom_app]
  change ((comparison d f g).hom ▷ h ≫
      (d.composition a.value b.value c.value).obj (f,g) ◁ (𝟙 h)) ≫
      (comparison d ((d.composition a.value b.value c.value).obj (f,g)) h).hom =
    (comparison d f g).hom ▷ h ≫
      (comparison d ((d.composition a.value b.value c.value).obj (f,g)) h).hom
  simp only [Bicategory.whiskerLeft_id, Category.comp_id]

/-- The whole natural right chart likewise retains the same original binary comparison components. -/
theorem rightIterationChart_app (a b c e : Obj d) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (rightIterationChart d a b c e).app ((f,g),h) = rightChart d f g h := by
  apply Iso.ext
  change (CategoryTheory.CompositionChoicePasting.paste
    (NatIso.prod (Iso.refl (𝟭 (a ⟶ b))) (d.comparison b.value c.value e.value))
    (d.comparison a.value b.value e.value)).hom.app (f,(g,h)) = (rightChart d f g h).hom
  rw [CategoryTheory.CompositionChoicePasting.paste_hom_app]
  change ((𝟙 f) ▷ (original b.value c.value e.value).obj (g,h) ≫
      f ◁ (comparison d g h).hom) ≫
      (comparison d f ((d.composition b.value c.value e.value).obj (g,h))).hom =
    f ◁ (comparison d g h).hom ≫
      (comparison d f ((d.composition b.value c.value e.value).obj (g,h))).hom
  simp only [Bicategory.id_whiskerRight, Category.id_comp]

/-- The natural transported associator is precisely the actual original component construction. -/
theorem associatorNatIso_app (a b c e : Obj d) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (associatorNatIso d a b c e).app ((f,g),h) = associator d f g h := by
  have hl := leftIterationChart_app d a b c e f g h
  have hr := rightIterationChart_app d a b c e f g h
  change ((leftIterationChart d a b c e).app ((f,g),h)).symm ≪≫
      (α_ f g h) ≪≫ (rightIterationChart d a b c e).app ((f,g),h) = _
  rw [hl,hr]
  rfl

end Obj
end CategoryTheory.Bicategory.CompositionTransport
