/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseTripleReadback
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseNaturality

@[expose] public section

/-!
# Derived associativity of the specified native inverse compositor

The SAME actual local Hom functors reflect the two entire compositor
paths. Original forward associator/compositor laws and actual local
counit naturality identify their common target triple comparison.
No inverse coherence equation is supplied in the input data.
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

set_option backward.isDefEq.respectTransparency false in
/-- The SAME specified inverse compositor retains the complete native associator equation. -/
theorem associator {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    D.prelax.map₂ (α_ f g h).hom ≫ (D.mapComp f (g ≫ h)).hom ≫
      D.prelax.map f ◁ (D.mapComp g h).hom =
    (D.mapComp (f ≫ g) h).hom ≫ (D.mapComp f g).hom ▷ D.prelax.map h ≫
      (α_ (D.prelax.map f) (D.prelax.map g) (D.prelax.map h)).hom := by
  apply (D.forwardEquivalence a d).functor.map_injective
  rw [(D.forwardEquivalence a d).functor.map_comp, (D.forwardEquivalence a d).functor.map_comp,
    (D.forwardEquivalence a d).functor.map_comp, (D.forwardEquivalence a d).functor.map_comp]
  rw [D.mapComp_hom_image, D.mapComp_hom_image]
  let G := D.prelax
  let Q := D.forward a d
  have hLeft := D.right_compositor_readback f g h
  have hRight := D.left_compositor_readback f g h
  have hCounit := D.mapIso_naturality (α_ f g h).hom
  have hTriple := D.triple_associator f g h
  change Q.map (G.map₂ (α_ f g h).hom) ≫
      (D.mapCompImage f (g ≫ h)).hom ≫ Q.map (G.map f ◁ (D.mapComp g h).hom) =
    (D.mapCompImage (f ≫ g) h).hom ≫ Q.map ((D.mapComp f g).hom ▷ G.map h) ≫
      Q.map (α_ (G.map f) (G.map g) (G.map h)).hom
  apply (cancel_mono (D.tripleRight f g h).hom).1
  have hLeftWhole := congrArg (fun t => Q.map (G.map₂ (α_ f g h).hom) ≫ t) hLeft
  rw [D.mapComp_hom_forward] at hLeftWhole
  simp only [Category.assoc]
  rw [hLeftWhole, hCounit]
  have hTripleWhole := congrArg (fun t => (D.mapCompImage (f ≫ g) h).hom ≫
    Q.map ((D.mapComp f g).hom ▷ G.map h) ≫ t) hTriple
  rw [hTripleWhole]
  rw [D.mapComp_hom_forward] at hRight
  have hRightWhole := congrArg (fun t => t ≫ (α_ f g h).hom) hRight
  simpa only [Category.assoc] using hRightWhole.symm

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
