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


public import MathlibExt.Algebra.Homology.MappingCylinderQuasiIso

/-! Client and axiom tests for arbitrary-map mapping cylinders. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.mappingCylinder

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G K F' G' : HomologicalComplex C c}
variable (f : F ⟶ G) (f' : F' ⟶ G')
variable (H : ∀ j, ∃ i, c.Rel i j)

example : F ⟶ HomologicalComplex.mappingCylinder f :=
  source f

example : G ⟶ HomologicalComplex.mappingCylinder f :=
  target f

example : HomologicalComplex.mappingCylinder f ⟶ G :=
  projection f

example : source f ≫ projection f = f :=
  source_projection f

example : target f ≫ projection f = 𝟙 G :=
  target_projection f

example (e : F ⟶ K) (g : G ⟶ K)
    (h : _root_.Homotopy e (f ≫ g)) :
    HomologicalComplex.mappingCylinder f ⟶ K :=
  desc f e g h

example : _root_.HomotopyEquiv G (HomologicalComplex.mappingCylinder f) :=
  homotopyEquiv f H

section QuasiIso

variable [∀ i, G.HasHomology i]
  [∀ i, (HomologicalComplex.mappingCylinder f).HasHomology i]

/-- The quasi-isomorphism API needs homology only for the two endpoint
complexes in the proved homotopy equivalence. In particular, it assumes
neither an abelian coefficient category nor homology for `F`. -/
example : QuasiIso (target f) := target_quasiIso f H

example : QuasiIso (projection f) := projection_quasiIso f H

end QuasiIso

example (a : Arrow.mk f ⟶ Arrow.mk f') :
    map f f' H a ≫ projection f' = projection f ≫ a.right :=
  map_projection f f' H a

example :
    (Arrow.rightFunc : Arrow (HomologicalComplex C c) ⥤ _) ⟶
      functor H :=
  targetNatTrans H

example :
    functor H ⟶
      (Arrow.rightFunc : Arrow (HomologicalComplex C c) ⥤ _) :=
  projectionNatTrans H

example :
    functor H ⋙ HomotopyCategory.quotient C c ≅
      (Arrow.rightFunc : Arrow (HomologicalComplex C c) ⥤ _) ⋙
        HomotopyCategory.quotient C c :=
  homotopyCategoryNatIso C c H

example :
    (HomotopyCategory.quotient C c).map (target f) ≫
        (homotopyCategoryNatIso C c H).hom.app (Arrow.mk f) =
      𝟙 ((HomotopyCategory.quotient C c).obj G) :=
  quotient_target_comp_homotopyCategoryNatIso_hom_app H (Arrow.mk f)

#print axioms HomologicalComplex.mappingCylinder.sourceTargetHomotopy
#print axioms HomologicalComplex.mappingCylinder.projectionCompTargetHomotopy
#print axioms HomologicalComplex.mappingCylinder.homotopyEquiv
#print axioms HomologicalComplex.mappingCylinder.homotopyCategoryNatIso
#print axioms HomologicalComplex.mappingCylinder.target_quasiIso

end HomologicalComplex.mappingCylinder

end
