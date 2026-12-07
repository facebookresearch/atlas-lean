/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Basic

/-!
# Actual unitors and associator on the given Hom categories

The native constraints use the chosen inverse functors, their units and
their counits. Their full forward images contain every inner and outer
comparison map. No native unitor or associator equation is supplied.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe uB vB wB vH wH

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.HomCategoryTransport

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {H : B → B → Type vH} [∀ a b, Category.{wH} (H a b)]
variable (d : Data H)

private theorem chartHom {C : Type uB} [Category.{wB} C]
    {X L L' R R' Y : C} (a : X ≅ L) (b : L ≅ L') (t : L' ≅ R')
    (c : R ≅ R') (e : Y ≅ R) :
    a.hom ≫ (b ≪≫ t ≪≫ c.symm).hom ≫ e.inv =
      (a ≪≫ b).hom ≫ t.hom ≫ (e ≪≫ c).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]

namespace Obj

/-- The entire left constraint retains the chosen inverse action and unit. -/
def leftUnitor {a b : Obj d} (f : a ⟶ b) : 𝟙 a ≫ f ≅ f :=
  (inverse d a b).mapIso
      (whiskerRightIso (identityComparison d a) ((forward d a b).obj f) ≪≫
        λ_ ((forward d a b).obj f)) ≪≫
    (d.equivalence a.value b.value).unitIso.symm.app f

/-- The right constraint uses the independent target identity comparison. -/
def rightUnitor {a b : Obj d} (f : a ⟶ b) : f ≫ 𝟙 b ≅ f :=
  (inverse d a b).mapIso
      (whiskerLeftIso ((forward d a b).obj f) (identityComparison d b) ≪≫
        ρ_ ((forward d a b).obj f)) ≪≫
    (d.equivalence a.value b.value).unitIso.symm.app f

/-- The left inner chart uses the actual counit of the first native composite. -/
def leftInside {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (forward d a c).obj (f ≫ g) ≫ (forward d c e).obj h ≅
      ((forward d a b).obj f ≫ (forward d b c).obj g) ≫ (forward d c e).obj h :=
  whiskerRightIso (binary d f g) ((forward d c e).obj h)

/-- The right inner chart retains the counit of the other native composite. -/
def rightInside {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (forward d a b).obj f ≫ (forward d b e).obj (g ≫ h) ≅
      (forward d a b).obj f ≫ ((forward d b c).obj g ≫ (forward d c e).obj h) :=
  whiskerLeftIso ((forward d a b).obj f) (binary d g h)

/-- The full left chart additionally retains the outer counit. -/
def leftChart {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (forward d a e).obj ((f ≫ g) ≫ h) ≅
      ((forward d a b).obj f ≫ (forward d b c).obj g) ≫ (forward d c e).obj h :=
  binary d (f ≫ g) h ≪≫ leftInside d f g h

/-- The full right chart uses its independent outer and inner counits. -/
def rightChart {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (forward d a e).obj (f ≫ (g ≫ h)) ≅
      (forward d a b).obj f ≫ ((forward d b c).obj g ≫ (forward d c e).obj h) :=
  binary d f (g ≫ h) ≪≫ rightInside d f g h

/-- The associator applies the same inverse functor to the original full associator paste. -/
def associator {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (f ≫ g) ≫ h ≅ f ≫ (g ≫ h) :=
  (inverse d a e).mapIso
    (leftInside d f g h ≪≫
      α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h) ≪≫
      (rightInside d f g h).symm)

/-- The entire mapped left unitor retains the identity and binary counits. -/
theorem forward_leftUnitor {a b : Obj d} (f : a ⟶ b) :
    (forward d a b).map (leftUnitor d f).hom =
      (binary d (𝟙 a) f).hom ≫
        (identityComparison d a).hom ▷ (forward d a b).obj f ≫
          (λ_ ((forward d a b).obj f)).hom := by
  let E := d.equivalence a.value b.value
  let i : (forward d a a).obj (𝟙 a) ≫ E.functor.obj f ≅ E.functor.obj f :=
    whiskerRightIso (identityComparison d a) (E.functor.obj f) ≪≫ λ_ (E.functor.obj f)
  have hm := E.functor.map_comp (E.inverse.map i.hom) (E.unitInv.app f)
  have hn := E.counit_naturality i.hom
  rw [E.counit_app_functor f] at hn
  have hResult := hm.trans hn
  change E.functor.map (E.inverse.map i.hom ≫ E.unitInv.app f) =
    E.counit.app ((forward d a a).obj (𝟙 a) ≫ E.functor.obj f) ≫ i.hom
  exact hResult

/-- The mapped right unitor preserves the independent target identity counit. -/
theorem forward_rightUnitor {a b : Obj d} (f : a ⟶ b) :
    (forward d a b).map (rightUnitor d f).hom =
      (binary d f (𝟙 b)).hom ≫
        (forward d a b).obj f ◁ (identityComparison d b).hom ≫
          (ρ_ ((forward d a b).obj f)).hom := by
  let E := d.equivalence a.value b.value
  let i : E.functor.obj f ≫ (forward d b b).obj (𝟙 b) ≅ E.functor.obj f :=
    whiskerLeftIso (E.functor.obj f) (identityComparison d b) ≪≫ ρ_ (E.functor.obj f)
  have hm := E.functor.map_comp (E.inverse.map i.hom) (E.unitInv.app f)
  have hn := E.counit_naturality i.hom
  rw [E.counit_app_functor f] at hn
  have hResult := hm.trans hn
  change E.functor.map (E.inverse.map i.hom ≫ E.unitInv.app f) =
    E.counit.app (E.functor.obj f ≫ (forward d b b).obj (𝟙 b)) ≫ i.hom
  exact hResult

/-- The full mapped associator includes both inner and both outer comparison components. -/
theorem forward_associator {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (forward d a e).map (associator d f g h).hom =
      (leftChart d f g h).hom ≫
        (α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h)).hom ≫
          (rightChart d f g h).inv := by
  let E := d.equivalence a.value e.value
  let i := leftInside d f g h ≪≫
    α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h) ≪≫
    (rightInside d f g h).symm
  change E.functor.map (E.inverse.map i.hom) = _
  rw [E.fun_inv_map]
  exact chartHom (binary d (f ≫ g) h) (leftInside d f g h)
    (α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h))
    (rightInside d f g h) (binary d f (g ≫ h))

/-- The full Iso readback preserves the chosen inverse construction. -/
theorem forward_associatorIso {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (forward d a e).mapIso (associator d f g h) =
      leftChart d f g h ≪≫
        α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h) ≪≫
          (rightChart d f g h).symm := by
  apply Iso.ext
  exact forward_associator d f g h

/-- The mapped associator commutes with the same entire evaluation charts. -/
@[reassoc]
theorem associator_characteristic {a b c e : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (forward d a e).map (associator d f g h).hom ≫ (rightChart d f g h).hom =
      (leftChart d f g h).hom ≫
        (α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h)).hom := by
  rw [forward_associator]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Obj

end CategoryTheory.Bicategory.HomCategoryTransport
