/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Basic
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Constraints
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Naturality
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Coherence

/-!
# Import client for the transported Hom-category bicategory

Every exported module of the Hom-category transport is imported here and
used through its own public names: the chosen local equivalences and their
composition functor, the counit comparisons, the constraints built from the
chosen inverse functors, the three-variable natural associator, and the
pentagon and triangle laws that install the bicategory structure.

The last section instantiates the construction at the identity presentation
of every Hom category, where the chosen equivalence is the reflexive one, and
reads the resulting bicategory back through the ambient notation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe uB vB wB vH wH

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.HomCategoryTransportImportClient

section General

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {H : B → B → Type vH} [∀ a b, Category.{wH} (H a b)]
variable (d : HomCategoryTransport.Data H)

example {a b c : HomCategoryTransport.Obj d} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    HomCategoryTransport.Obj.whiskerLeft d f θ ≫
        HomCategoryTransport.Obj.whiskerRight d η i =
      HomCategoryTransport.Obj.whiskerRight d η h ≫
        HomCategoryTransport.Obj.whiskerLeft d g θ :=
  HomCategoryTransport.Obj.whisker_exchange d η θ

example {a b c : HomCategoryTransport.Obj d} (f : a ⟶ b) {g h i : b ⟶ c}
    (η : g ⟶ h) (θ : h ⟶ i) :
    HomCategoryTransport.Obj.whiskerLeft d f (η ≫ θ) =
      HomCategoryTransport.Obj.whiskerLeft d f η ≫
        HomCategoryTransport.Obj.whiskerLeft d f θ :=
  HomCategoryTransport.Obj.whiskerLeft_comp d f η θ

example {a b c : HomCategoryTransport.Obj d} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    HomCategoryTransport.Obj.whiskerRight d (η ≫ θ) i =
      HomCategoryTransport.Obj.whiskerRight d η i ≫
        HomCategoryTransport.Obj.whiskerRight d θ i :=
  HomCategoryTransport.Obj.comp_whiskerRight d η θ i

example {a b c : HomCategoryTransport.Obj d} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (HomCategoryTransport.Obj.forward d a c).map
        (HomCategoryTransport.Obj.whiskerLeft d f η) =
      (HomCategoryTransport.Obj.binary d f g).hom ≫
        (HomCategoryTransport.Obj.forward d a b).obj f ◁
            (HomCategoryTransport.Obj.forward d b c).map η ≫
          (HomCategoryTransport.Obj.binary d f h).inv :=
  HomCategoryTransport.Obj.forward_whiskerLeft d f η

example {a b c : HomCategoryTransport.Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (HomCategoryTransport.Obj.binaryFamilyIso d a b c).app (f, g) =
      HomCategoryTransport.Obj.binary d f g :=
  HomCategoryTransport.Obj.binaryFamilyIso_app d f g

example {a b : HomCategoryTransport.Obj d} (f : a ⟶ b) :
    (HomCategoryTransport.Obj.forward d a b).map
        (HomCategoryTransport.Obj.leftUnitor d f).hom =
      (HomCategoryTransport.Obj.binary d (𝟙 a) f).hom ≫
        (HomCategoryTransport.Obj.identityComparison d a).hom ▷
            (HomCategoryTransport.Obj.forward d a b).obj f ≫
          (λ_ ((HomCategoryTransport.Obj.forward d a b).obj f)).hom :=
  HomCategoryTransport.Obj.forward_leftUnitor d f

example {a b c e : HomCategoryTransport.Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (HomCategoryTransport.Obj.forward d a e).map
        (HomCategoryTransport.Obj.associator d f g h).hom =
      (HomCategoryTransport.Obj.leftChart d f g h).hom ≫
        (α_ ((HomCategoryTransport.Obj.forward d a b).obj f)
            ((HomCategoryTransport.Obj.forward d b c).obj g)
            ((HomCategoryTransport.Obj.forward d c e).obj h)).hom ≫
          (HomCategoryTransport.Obj.rightChart d f g h).inv :=
  HomCategoryTransport.Obj.forward_associator d f g h

example {a b c e : HomCategoryTransport.Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (HomCategoryTransport.Obj.leftImageChart d a b c e).app ((f, g), h) =
      HomCategoryTransport.Obj.leftChart d f g h :=
  HomCategoryTransport.Obj.leftImageChart_app d f g h

example {a b c e : HomCategoryTransport.Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (HomCategoryTransport.Obj.associatorNatIso d a b c e).app ((f, g), h) =
      HomCategoryTransport.Obj.associator d f g h :=
  HomCategoryTransport.Obj.associatorNatIso_app d f g h

example {a b c e t : HomCategoryTransport.Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    HomCategoryTransport.Obj.whiskerRight d
          (HomCategoryTransport.Obj.associator d f g h).hom i ≫
        (HomCategoryTransport.Obj.associator d f (g ≫ h) i).hom ≫
          HomCategoryTransport.Obj.whiskerLeft d f
            (HomCategoryTransport.Obj.associator d g h i).hom =
      (HomCategoryTransport.Obj.associator d (f ≫ g) h i).hom ≫
        (HomCategoryTransport.Obj.associator d f g (h ≫ i)).hom :=
  HomCategoryTransport.Obj.pentagon d f g h i

example {a b c : HomCategoryTransport.Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (HomCategoryTransport.Obj.associator d f (𝟙 b) g).hom ≫
        HomCategoryTransport.Obj.whiskerLeft d f
          (HomCategoryTransport.Obj.leftUnitor d g).hom =
      HomCategoryTransport.Obj.whiskerRight d
        (HomCategoryTransport.Obj.rightUnitor d f).hom g :=
  HomCategoryTransport.Obj.triangle d f g

example : Bicategory.{wH, vH} (HomCategoryTransport.Obj d) := inferInstance

end General

section Identity

variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- The identity presentation keeps every original Hom category and its arrows. -/
private def identityData : HomCategoryTransport.Data (fun a b : B => (a ⟶ b)) where
  equivalence _ _ := CategoryTheory.Equivalence.refl

example : Bicategory.{wB, vB}
    (HomCategoryTransport.Obj (identityData (B := B))) := inferInstance

example {a b c e t : HomCategoryTransport.Obj (identityData (B := B))}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (α_ f g h).hom ▷ i ≫ (α_ f (g ≫ h) i).hom ≫ f ◁ (α_ g h i).hom =
      (α_ (f ≫ g) h i).hom ≫ (α_ f g (h ≫ i)).hom :=
  Bicategory.pentagon f g h i

example {a b c : HomCategoryTransport.Obj (identityData (B := B))}
    (f : a ⟶ b) (g : b ⟶ c) :
    (α_ f (𝟙 b) g).hom ≫ f ◁ (λ_ g).hom = (ρ_ f).hom ▷ g :=
  Bicategory.triangle f g

end Identity

end CategoryTheory.Bicategory.HomCategoryTransportImportClient

#print axioms CategoryTheory.Bicategory.HomCategoryTransport.Obj.bicategory
#print axioms CategoryTheory.Bicategory.HomCategoryTransport.Obj.pentagon
#print axioms CategoryTheory.Bicategory.HomCategoryTransport.Obj.triangle
#print axioms CategoryTheory.Bicategory.HomCategoryTransport.Obj.associatorNatIso_app
#print axioms CategoryTheory.Bicategory.HomCategoryTransport.Obj.whisker_exchange
