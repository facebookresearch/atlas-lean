/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseForwardAssociator
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseImageNaturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.LocalInverseTriplePasting

@[expose] public section

/-!
# Actual full triple image readbacks of the specified inverse

Both triple comparison paths retain the SAME original forward
compositors and three actual local counits. The given inverse
compositors are the proved fully faithful lifts; their whole image
readbacks derive the two common target pastings.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

/-- The complete actual right triple comparison from original forward compositors and SAME local counits. -/
def tripleRight {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).obj (D.prelax.map f ≫ (D.prelax.map g ≫ D.prelax.map h)) ≅ f ≫ (g ≫ h) :=
  D.forwardComp (D.prelax.map f) (D.prelax.map g ≫ D.prelax.map h) ≪≫
    Bicategory.whiskerLeftIso ((D.forward a b).obj (D.prelax.map f))
      (D.forwardComp (D.prelax.map g) (D.prelax.map h)) ≪≫
    Bicategory.localCounitTripleRight (D.mapIso f) (D.mapIso g) (D.mapIso h)

/-- The complete actual left triple comparison retains its original orientation and SAME three local counits. -/
def tripleLeft {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).obj ((D.prelax.map f ≫ D.prelax.map g) ≫ D.prelax.map h) ≅ (f ≫ g) ≫ h :=
  D.forwardComp (D.prelax.map f ≫ D.prelax.map g) (D.prelax.map h) ≪≫
    Bicategory.whiskerRightIso (D.forwardComp (D.prelax.map f) (D.prelax.map g))
      ((D.forward c d).obj (D.prelax.map h)) ≪≫
    Bicategory.localCounitTripleLeft (D.mapIso f) (D.mapIso g) (D.mapIso h)

set_option backward.isDefEq.respectTransparency false in
/-- The SAME two actual triple comparisons retain the complete original associator square. -/
theorem triple_associator {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).map (α_ (D.prelax.map f) (D.prelax.map g) (D.prelax.map h)).hom ≫
      (D.tripleRight f g h).hom = (D.tripleLeft f g h).hom ≫ (α_ f g h).hom := by
  dsimp only [tripleRight, tripleLeft, Iso.trans_hom, Iso.trans,
    Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
  have hF := D.forward_associator (D.prelax.map f) (D.prelax.map g) (D.prelax.map h)
  have hTail := congrArg (fun t => t ≫
    (Bicategory.localCounitTripleRight (D.mapIso f) (D.mapIso g) (D.mapIso h)).hom) hF
  simp only [Category.assoc] at hTail ⊢
  exact hTail.trans (congrArg (fun t => (D.forwardComp (D.prelax.map f ≫ D.prelax.map g) (D.prelax.map h)).hom ≫
    (D.forwardComp (D.prelax.map f) (D.prelax.map g)).hom ▷ (D.forward c d).obj (D.prelax.map h) ≫ t)
      (Bicategory.localCounitTriple_associator (D.mapIso f) (D.mapIso g) (D.mapIso h)))

set_option backward.isDefEq.respectTransparency false in
/-- The two actual right-associated inverse compositor images retain the SAME whole original target counit. -/
theorem right_compositor_readback {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).map (D.mapComp f (g ≫ h)).hom ≫
      (D.forward a d).map (D.prelax.map f ◁ (D.mapComp g h).hom) ≫
        (D.tripleRight f g h).hom = (D.mapIso (f ≫ (g ≫ h))).hom := by
  let G := D.prelax
  let Q := D.forward a d
  have hOuter := D.mapComp_counit f (g ≫ h)
  have hInner := D.mapComp_counit g h
  have hComp := D.forwardComp_naturality_right (G.map f) (D.mapComp g h).hom
  let J := (D.forward b d).mapIso (D.mapComp g h) ≪≫ D.forwardComp (G.map g) (G.map h)
  have hSwap := Bicategory.whisker_exchange (D.mapIso f).hom J.hom
  dsimp only [tripleRight, Iso.trans_hom, Iso.trans, Bicategory.whiskerLeftIso,
    Bicategory.localCounitTripleRight, Bicategory.whiskerRightIso]
  simp only [Bicategory.whiskerLeft_comp]
  have hCompWhole := congrArg (fun t => (D.forward a d).map (D.mapComp f (g ≫ h)).hom ≫ t ≫
    (D.forward a b).obj (G.map f) ◁ (D.forwardComp (G.map g) (G.map h)).hom ≫
    (D.mapIso f).hom ▷ ((D.forward b c).obj (G.map g) ≫ (D.forward c d).obj (G.map h)) ≫
    f ◁ ((D.mapIso g).hom ▷ (D.forward c d).obj (G.map h)) ≫ f ◁ g ◁ (D.mapIso h).hom) hComp
  simp only [Category.assoc] at hCompWhole
  rw [hCompWhole]
  have hSwapExpanded := hSwap
  dsimp only [J, Iso.trans_hom, Iso.trans, Functor.mapIso] at hSwapExpanded
  simp only [Bicategory.whiskerLeft_comp, Category.assoc] at hSwapExpanded
  have hSwapWhole := congrArg (fun t => (D.forward a d).map (D.mapComp f (g ≫ h)).hom ≫
    (D.forwardComp (G.map f) (G.map (g ≫ h))).hom ≫ t ≫
    f ◁ ((D.mapIso g).hom ▷ (D.forward c d).obj (G.map h)) ≫ f ◁ g ◁ (D.mapIso h).hom) hSwapExpanded
  simp only [Category.assoc] at hSwapWhole
  rw [hSwapWhole]
  have hInnerWhisker := congrArg (fun t => f ◁ t) hInner
  simp only [Bicategory.whiskerLeft_comp] at hInnerWhisker
  have hInnerWhole := congrArg (fun t => (D.forward a d).map (D.mapComp f (g ≫ h)).hom ≫
    (D.forwardComp (G.map f) (G.map (g ≫ h))).hom ≫
    (D.mapIso f).hom ▷ (D.forward b d).obj (G.map (g ≫ h)) ≫ t) hInnerWhisker
  rw [hInnerWhole]
  exact hOuter

set_option backward.isDefEq.respectTransparency false in
/-- The two actual left-associated inverse compositor images retain their SAME whole original target counit. -/
theorem left_compositor_readback {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).map (D.mapComp (f ≫ g) h).hom ≫
      (D.forward a d).map ((D.mapComp f g).hom ▷ D.prelax.map h) ≫
        (D.tripleLeft f g h).hom = (D.mapIso ((f ≫ g) ≫ h)).hom := by
  let G := D.prelax
  have hOuter := D.mapComp_counit (f ≫ g) h
  have hInner := D.mapComp_counit f g
  have hComp := D.forwardComp_naturality_left (D.mapComp f g).hom (G.map h)
  dsimp only [tripleLeft, Iso.trans_hom, Iso.trans, Bicategory.whiskerRightIso,
    Bicategory.localCounitTripleLeft, Bicategory.whiskerLeftIso]
  simp only [Category.assoc, Bicategory.comp_whiskerRight]
  have hCompWhole := congrArg (fun t => (D.forward a d).map (D.mapComp (f ≫ g) h).hom ≫ t ≫
    ((D.forwardComp (G.map f) (G.map g)).hom ▷ (D.forward c d).obj (G.map h)) ≫
    (((D.mapIso f).hom ▷ (D.forward b c).obj (G.map g)) ▷ (D.forward c d).obj (G.map h)) ≫
    ((f ◁ (D.mapIso g).hom) ▷ (D.forward c d).obj (G.map h)) ≫
    (f ≫ g) ◁ (D.mapIso h).hom) hComp
  simp only [Category.assoc] at hCompWhole
  rw [hCompWhole]
  have hInnerWhisker := congrArg (fun t => t ▷ (D.forward c d).obj (G.map h)) hInner
  simp only [Bicategory.comp_whiskerRight] at hInnerWhisker
  have hInnerWhole := congrArg (fun t => (D.forward a d).map (D.mapComp (f ≫ g) h).hom ≫
    (D.forwardComp (G.map (f ≫ g)) (G.map h)).hom ≫ t ≫ (f ≫ g) ◁ (D.mapIso h).hom) hInnerWhisker
  simp only [Category.assoc] at hInnerWhole
  rw [hInnerWhole]
  exact hOuter

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
