/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Constraints
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportNaturality

/-!
# Full naturality of the native constraints

The entire binary counit square supplies both iteration charts. These
charts and the original natural associator give a natural Iso on all
three native Hom inputs. Its components are the chosen inverse-functor
constraints. The same actual unit charts prove both unitor naturalities.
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

namespace Obj

/-- The full binary natural Iso has exactly the actual counit components. -/
theorem binaryFamilyIso_app {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (binaryFamilyIso d a b c).app (f, g) = binary d f g := by
  apply Iso.ext
  change (𝟙 _) ≫ (binary d f g).hom ≫ (𝟙 _) = (binary d f g).hom
  simp only [Category.id_comp, Category.comp_id]

/-- The full actual left iteration of the native binary functor. -/
def leftIteration (a b c e : Obj d) :
    ((a ⟶ b) × (b ⟶ c)) × (c ⟶ e) ⥤ (a ⟶ e) :=
  (composition d a.value b.value c.value).prod (𝟭 (c ⟶ e)) ⋙
    composition d a.value c.value e.value

/-- The right iteration retains the literal reassociation of all three inputs. -/
def rightIteration (a b c e : Obj d) :
    ((a ⟶ b) × (b ⟶ c)) × (c ⟶ e) ⥤ (a ⟶ e) :=
  CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e) ⋙
    (𝟭 (a ⟶ b)).prod (composition d b.value c.value e.value) ⋙
      composition d a.value b.value e.value

/-- The full forward left chart is pasted from the two actual binary counit squares. -/
def leftImageChart (a b c e : Obj d) :
    leftIteration d a b c e ⋙ forward d a e ≅
      ((forward d a b).prod (forward d b c)).prod (forward d c e) ⋙
        (CompositionTransport.original a.value b.value c.value).prod (𝟭 (c.value ⟶ e.value)) ⋙
          CompositionTransport.original a.value c.value e.value :=
  Functor.isoWhiskerLeft
      ((composition d a.value b.value c.value).prod (𝟭 (c ⟶ e)))
      (binaryFamilyIso d a c e) ≪≫
    Functor.isoWhiskerRight
      (NatIso.prod (binaryFamilyIso d a b c) (Iso.refl (forward d c e)))
      (CompositionTransport.original a.value c.value e.value)

/-- The full forward right chart keeps the other two binary counit squares. -/
def rightImageChart (a b c e : Obj d) :
    rightIteration d a b c e ⋙ forward d a e ≅
      ((forward d a b).prod (forward d b c)).prod (forward d c e) ⋙
        CategoryTheory.prod.associator (a.value ⟶ b.value) (b.value ⟶ c.value)
          (c.value ⟶ e.value) ⋙
        (𝟭 (a.value ⟶ b.value)).prod (CompositionTransport.original b.value c.value e.value) ⋙
          CompositionTransport.original a.value b.value e.value :=
  Functor.isoWhiskerLeft
      (CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e) ⋙
        (𝟭 (a ⟶ b)).prod (composition d b.value c.value e.value))
      (binaryFamilyIso d a b e) ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e))
      (Functor.isoWhiskerRight
        (NatIso.prod (Iso.refl (forward d a b)) (binaryFamilyIso d b c e))
        (CompositionTransport.original a.value b.value e.value))

/-- The whole left chart reads back as the same outer and inner counit Iso. -/
theorem leftImageChart_app {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (leftImageChart d a b c e).app ((f, g), h) = leftChart d f g h := by
  apply Iso.ext
  have ho : (binaryFamilyIso d a c e).hom.app (f ≫ g, h) = (binary d (f ≫ g) h).hom :=
    congrArg Iso.hom (binaryFamilyIso_app d (f ≫ g) h)
  have hi : (binaryFamilyIso d a b c).hom.app (f, g) = (binary d f g).hom :=
    congrArg Iso.hom (binaryFamilyIso_app d f g)
  dsimp only [Functor.comp_obj, Functor.prod_obj, CompositionTransport.original]
  change (binaryFamilyIso d a c e).hom.app (f ≫ g, h) ≫
      ((binaryFamilyIso d a b c).hom.app (f, g) ▷ (forward d c e).obj h ≫
        ((forward d a b).obj f ≫ (forward d b c).obj g) ◁ (𝟙 _)) = _
  rw [ho, hi]
  change (binary d (f ≫ g) h).hom ≫
      ((binary d f g).hom ▷ (forward d c e).obj h ≫
        ((forward d a b).obj f ≫ (forward d b c).obj g) ◁ (𝟙 ((forward d c e).obj h))) =
      (binary d (f ≫ g) h ≪≫ whiskerRightIso (binary d f g) ((forward d c e).obj h)).hom
  simp only [Bicategory.whiskerLeft_id, Category.comp_id,
    Iso.trans_hom, whiskerRightIso_hom]

/-- The whole right chart retains its independent original components. -/
theorem rightImageChart_app {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (rightImageChart d a b c e).app ((f, g), h) = rightChart d f g h := by
  apply Iso.ext
  have ho : (binaryFamilyIso d a b e).hom.app (f, g ≫ h) = (binary d f (g ≫ h)).hom :=
    congrArg Iso.hom (binaryFamilyIso_app d f (g ≫ h))
  have hi : (binaryFamilyIso d b c e).hom.app (g, h) = (binary d g h).hom :=
    congrArg Iso.hom (binaryFamilyIso_app d g h)
  dsimp only [Functor.comp_obj, Functor.prod_obj, CompositionTransport.original]
  change (binaryFamilyIso d a b e).hom.app (f, g ≫ h) ≫
      ((𝟙 _) ▷ (forward d b e).obj (g ≫ h) ≫
        (forward d a b).obj f ◁ (binaryFamilyIso d b c e).hom.app (g, h)) = _
  rw [ho, hi]
  change (binary d f (g ≫ h)).hom ≫
      ((𝟙 ((forward d a b).obj f)) ▷ (forward d b e).obj (g ≫ h) ≫
        (forward d a b).obj f ◁ (binary d g h).hom) =
      (binary d f (g ≫ h) ≪≫ whiskerLeftIso ((forward d a b).obj f) (binary d g h)).hom
  simp only [Bicategory.id_whiskerRight, Category.id_comp,
    Iso.trans_hom, whiskerLeftIso_hom]

/-- The original full associator is pasted between the two actual forward charts. -/
def imageAssociatorIso (a b c e : Obj d) :
    leftIteration d a b c e ⋙ forward d a e ≅
      rightIteration d a b c e ⋙ forward d a e :=
  leftImageChart d a b c e ≪≫
    Functor.isoWhiskerLeft
      (((forward d a b).prod (forward d b c)).prod (forward d c e))
      (CompositionTransport.originalAssociator a.value b.value c.value e.value) ≪≫
    (rightImageChart d a b c e).symm

/-- Every component of the full forward associator is the same complete constraint word. -/
theorem imageAssociatorIso_app {a b c e : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (imageAssociatorIso d a b c e).app ((f, g), h) =
      leftChart d f g h ≪≫
        α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h) ≪≫
          (rightChart d f g h).symm := by
  change (leftImageChart d a b c e).app ((f, g), h) ≪≫
      α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h) ≪≫
      ((rightImageChart d a b c e).app ((f, g), h)).symm = _
  rw [leftImageChart_app, rightImageChart_app]
  rfl

/-- Faithful reflection gives the entire natural associator on the native categories. -/
def associatorNatIso (a b c e : Obj d) :
    leftIteration d a b c e ≅ rightIteration d a b c e :=
  Functor.fullyFaithfulCancelRight (d.equivalence a.value e.value).functor
    (imageAssociatorIso d a b c e)

/-- Reflection preserves the specified inverse-functor associator at every input. -/
theorem associatorNatIso_app {a b c e : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (associatorNatIso d a b c e).app ((f, g), h) = associator d f g h := by
  apply Iso.ext
  apply (d.equivalence a.value e.value).functor.map_injective
  have hm := (d.equivalence a.value e.value).functor.map_preimage
    (X := (f ≫ g) ≫ h) (Y := f ≫ (g ≫ h))
    (show (d.equivalence a.value e.value).functor.obj ((f ≫ g) ≫ h) ⟶
      (d.equivalence a.value e.value).functor.obj (f ≫ (g ≫ h)) from
      (imageAssociatorIso d a b c e).hom.app ((f, g), h))
  have hi := congrArg Iso.hom (imageAssociatorIso_app d f g h)
  have hf := congrArg Iso.hom (forward_associatorIso d f g h)
  exact hm.trans (hi.trans hf.symm)

/-- Naturality of the left unitor follows from its complete forward image. -/
@[reassoc]
theorem leftUnitor_naturality {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerLeft d (𝟙 a) η ≫ (leftUnitor d g).hom = (leftUnitor d f).hom ≫ η := by
  apply (d.equivalence a.value b.value).functor.map_injective
  change (forward d a b).map (whiskerLeft d (𝟙 a) η ≫ (leftUnitor d g).hom) =
    (forward d a b).map ((leftUnitor d f).hom ≫ η)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    forward_whiskerLeft, forward_leftUnitor, forward_leftUnitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [Bicategory.whisker_exchange_assoc, Bicategory.leftUnitor_naturality]

/-- Naturality of the right unitor retains the independent target identity chart. -/
@[reassoc]
theorem rightUnitor_naturality {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerRight d η (𝟙 b) ≫ (rightUnitor d g).hom = (rightUnitor d f).hom ≫ η := by
  apply (d.equivalence a.value b.value).functor.map_injective
  change (forward d a b).map (whiskerRight d η (𝟙 b) ≫ (rightUnitor d g).hom) =
    (forward d a b).map ((rightUnitor d f).hom ≫ η)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    forward_whiskerRight, forward_rightUnitor, forward_rightUnitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whisker_exchange_assoc, Bicategory.rightUnitor_naturality]

/-- The native left unit law is exactly the whole unitor naturality square. -/
theorem id_whiskerLeft {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerLeft d (𝟙 a) η = (leftUnitor d f).hom ≫ η ≫ (leftUnitor d g).inv := by
  apply (cancel_mono (leftUnitor d g).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    leftUnitor_naturality d η

/-- The native right unit law preserves the complete right unitor. -/
theorem whiskerRight_id {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerRight d η (𝟙 b) = (rightUnitor d f).hom ≫ η ≫ (rightUnitor d g).inv := by
  apply (cancel_mono (rightUnitor d g).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    rightUnitor_naturality d η

end Obj

end CategoryTheory.Bicategory.HomCategoryTransport
