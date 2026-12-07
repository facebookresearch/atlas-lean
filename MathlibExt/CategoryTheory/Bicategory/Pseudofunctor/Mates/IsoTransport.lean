/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.RightTransport

/-!
# Original adjunction Iso transports commute with native pseudofunctor mapping

Both left- and right-adjoint transports retain their literal original
whiskered units and counits. The original oplax/lax compositor
naturalities identify the mapped units and counits with the same
transports of the native mapped adjunction. The entire adjunction
comparisons follow from these two actual cap equations.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open CategoryTheory Category Bicategory

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {a b : A} {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- Mapping the left-adjoint transport keeps its actual unit and original compositor. -/
theorem mapAdjunction_ofIsoLeft_unit (F : A ⥤ᵖ B) (adj : f ⊣ g) (e : f ≅ f') :
    (F.mapAdjunction (adj.ofIsoLeft e)).unit =
      ((F.mapAdjunction adj).ofIsoLeft (F.map₂Iso e)).unit := by
  change (F.mapId a).inv ≫ F.map₂ (adj.unit ≫ e.hom ▷ g) ≫
      (F.mapComp f' g).hom =
    ((F.mapId a).inv ≫ F.map₂ adj.unit ≫ (F.mapComp f g).hom) ≫
      F.map₂ e.hom ▷ F.map g
  rw [F.map₂_comp]
  have hNat : F.map₂ (e.hom ▷ g) ≫ (F.mapComp f' g).hom =
      (F.mapComp f g).hom ≫ (F.map₂ e.hom ▷ F.map g) := by
    simpa only [Pseudofunctor.toOplax] using
      (F.toOplax.mapComp_naturality_left e.hom g)
  simpa only [Category.assoc] using
    congrArg (fun z => (F.mapId a).inv ≫ F.map₂ adj.unit ≫ z) hNat

/-- The independent mapped left transport keeps its inverse-Iso counit on the original side. -/
theorem mapAdjunction_ofIsoLeft_counit (F : A ⥤ᵖ B) (adj : f ⊣ g) (e : f ≅ f') :
    (F.mapAdjunction (adj.ofIsoLeft e)).counit =
      ((F.mapAdjunction adj).ofIsoLeft (F.map₂Iso e)).counit := by
  change (F.mapComp g f').inv ≫ F.map₂ (g ◁ e.inv ≫ adj.counit) ≫
      (F.mapId b).hom =
    (F.map g ◁ F.map₂ e.inv) ≫
      ((F.mapComp g f).inv ≫ F.map₂ adj.counit ≫ (F.mapId b).hom)
  rw [F.map₂_comp]
  have hNat : (F.mapComp g f').inv ≫ F.map₂ (g ◁ e.inv) =
      (F.map g ◁ F.map₂ e.inv) ≫ (F.mapComp g f).inv := by
    simpa only [Pseudofunctor.toLax] using
      (F.toLax.mapComp_naturality_right g e.inv)
  simpa only [Category.assoc] using
    congrArg (fun z => z ≫ F.map₂ adj.counit ≫ (F.mapId b).hom) hNat

/-- Both actual left-transport caps and their triangle proofs give the whole mapped adjunction. -/
theorem mapAdjunction_ofIsoLeft (F : A ⥤ᵖ B) (adj : f ⊣ g) (e : f ≅ f') :
    F.mapAdjunction (adj.ofIsoLeft e) = (F.mapAdjunction adj).ofIsoLeft (F.map₂Iso e) := by
  ext
  · exact mapAdjunction_ofIsoLeft_unit F adj e
  · exact mapAdjunction_ofIsoLeft_counit F adj e

/-- Mapping the original right-adjoint transport keeps its exact inverse-Iso unit. -/
theorem mapAdjunction_ofIsoRight_unit (F : A ⥤ᵖ B) (adj : f ⊣ g) (e : g' ≅ g) :
    (F.mapAdjunction (adj.ofIsoRight e)).unit =
      ((F.mapAdjunction adj).ofIsoRight (F.map₂Iso e)).unit := by
  change (F.mapId a).inv ≫ F.map₂ (adj.unit ≫ f ◁ e.inv) ≫
      (F.mapComp f g').hom =
    ((F.mapId a).inv ≫ F.map₂ adj.unit ≫ (F.mapComp f g).hom) ≫
      F.map f ◁ F.map₂ e.inv
  rw [F.map₂_comp]
  have hNat : F.map₂ (f ◁ e.inv) ≫ (F.mapComp f g').hom =
      (F.mapComp f g).hom ≫ (F.map f ◁ F.map₂ e.inv) := by
    simpa only [Pseudofunctor.toOplax] using
      (F.toOplax.mapComp_naturality_right f e.inv)
  simpa only [Category.assoc] using
    congrArg (fun z => (F.mapId a).inv ≫ F.map₂ adj.unit ≫ z) hNat

/-- The independent mapped right transport keeps its original forward-Iso counit. -/
theorem mapAdjunction_ofIsoRight_counit (F : A ⥤ᵖ B) (adj : f ⊣ g) (e : g' ≅ g) :
    (F.mapAdjunction (adj.ofIsoRight e)).counit =
      ((F.mapAdjunction adj).ofIsoRight (F.map₂Iso e)).counit := by
  change (F.mapComp g' f).inv ≫ F.map₂ (e.hom ▷ f ≫ adj.counit) ≫
      (F.mapId b).hom =
    (F.map₂ e.hom ▷ F.map f) ≫
      ((F.mapComp g f).inv ≫ F.map₂ adj.counit ≫ (F.mapId b).hom)
  rw [F.map₂_comp]
  have hNat : (F.mapComp g' f).inv ≫ F.map₂ (e.hom ▷ f) =
      (F.map₂ e.hom ▷ F.map f) ≫ (F.mapComp g f).inv := by
    simpa only [Pseudofunctor.toLax] using
      (F.toLax.mapComp_naturality_left e.hom f)
  simpa only [Category.assoc] using
    congrArg (fun z => z ≫ F.map₂ adj.counit ≫ (F.mapId b).hom) hNat

/-- Both actual right-transport caps give the whole native mapped adjunction. -/
theorem mapAdjunction_ofIsoRight (F : A ⥤ᵖ B) (adj : f ⊣ g) (e : g' ≅ g) :
    F.mapAdjunction (adj.ofIsoRight e) = (F.mapAdjunction adj).ofIsoRight (F.map₂Iso e) := by
  ext
  · exact mapAdjunction_ofIsoRight_unit F adj e
  · exact mapAdjunction_ofIsoRight_counit F adj e

/-- Mapping the original symmetric equivalence preserves the actual inverted counit as its unit. -/
theorem mapEquivalenceViaAdjunction_symm_unit (F : A ⥤ᵖ B) (e : a ≌ b) :
    (F.mapEquivalenceViaAdjunction e).symm.toAdjunction.unit =
      (F.mapAdjunction e.symm.toAdjunction).unit := by
  change ((F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b).inv =
    (F.mapId b).inv ≫ F.map₂ e.counit.inv ≫ (F.mapComp e.inv e.hom).hom
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Category.assoc]

/-- Its independent symmetric counit retains the original inverted unit under native mapping. -/
theorem mapEquivalenceViaAdjunction_symm_counit (F : A ⥤ᵖ B) (e : a ≌ b) :
    (F.mapEquivalenceViaAdjunction e).symm.toAdjunction.counit =
      (F.mapAdjunction e.symm.toAdjunction).counit := by
  change ((F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv).inv =
    (F.mapComp e.hom e.inv).inv ≫ F.map₂ e.unit.inv ≫ (F.mapId a).hom
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Category.assoc]

/-- Both actual symmetric caps identify the whole mapped original adjunction. -/
theorem mapEquivalenceViaAdjunction_symm_adjunction (F : A ⥤ᵖ B) (e : a ≌ b) :
    (F.mapEquivalenceViaAdjunction e).symm.toAdjunction =
      F.mapAdjunction e.symm.toAdjunction := by
  ext
  · exact mapEquivalenceViaAdjunction_symm_unit F e
  · exact mapEquivalenceViaAdjunction_symm_counit F e

end CategoryTheory.Pseudofunctor
