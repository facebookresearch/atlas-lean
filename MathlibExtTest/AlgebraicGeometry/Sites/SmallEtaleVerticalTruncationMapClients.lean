/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleVerticalTruncationMap

/-!
# Typed degree-two and degree-three vertical-map clients

The coefficient is the actual constant lifted integral abelian sheaf on
the original small étale site. Its section is the actual constant-sheaf
adjunction unit applied to the lifted integer `3`. Degree-two doubling
and degree-three negation use genuine sheaf and derived-complex maps.
After the actual vertical map and cohomology-sheaf comparison, they give
twice and minus that same section.

No identification of all global sections with the integers, affine
acyclicity, quasi-coherence or target projectivity is assumed. The final
clients also type the complete native single-to-truncation formula and
the unit characteristic on a general bounded-below complex. No
spectral-sequence edge equality is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.SmallEtaleVerticalTruncationMap

universe u w vR vAb

variable (X : AlgebraicGeometry.Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The actual constant integral coefficient sheaf in the common universe. -/
def liftedIntegralCoefficient : Sh :=
  (constantSheaf X.smallEtaleTopology Ab).obj (AddCommGrpCat.of (ULift.{max u w} ℤ))

/-- Its literal section from the original constant-sheaf/global-sections adjunction. -/
def liftedThreeSection : Γ.obj (liftedIntegralCoefficient X) :=
  ((constantSheafΓAdj X.smallEtaleTopology Ab).unit.app
    (AddCommGrpCat.of (ULift.{max u w} ℤ))) (ULift.up (3 : ℤ))

def degreeTwoComplex : CochainComplex Sh ℤ :=
  (CochainComplex.singleFunctor Sh 2).obj (liftedIntegralCoefficient X)

def degreeThreeComplex : CochainComplex Sh ℤ :=
  (CochainComplex.singleFunctor Sh 3).obj (liftedIntegralCoefficient X)

/-- The actual canonical derived degree-two class determined by that section. -/
def degreeTwoClass : (H 2).obj (RΓ.obj (DerivedCategory.Q.obj (degreeTwoComplex X))) :=
  smallEtaleCanonicalCochainSingleUnit X (liftedIntegralCoefficient X) 2 (liftedThreeSection X)

/-- The actual canonical derived degree-three class determined by the same section. -/
def degreeThreeClass : (H 3).obj (RΓ.obj (DerivedCategory.Q.obj (degreeThreeComplex X))) :=
  smallEtaleCanonicalCochainSingleUnit X (liftedIntegralCoefficient X) 3 (liftedThreeSection X)

/-- Degree two: the original singleton class is recovered by the actual vertical map. -/
theorem degreeTwo_vertical_unit :
    Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 2 (liftedIntegralCoefficient X)).hom
      (smallEtaleCanonicalVerticalTruncationMap X (degreeTwoComplex X) 2 2 (degreeTwoClass X)) =
        liftedThreeSection X := by
  have h := smallEtaleCanonicalCochainSingleUnit_vertical X (liftedIntegralCoefficient X) 2
  have hs := congrArg
    (fun f : Γ.obj (liftedIntegralCoefficient X) ⟶ Γ.obj (liftedIntegralCoefficient X) =>
      f (liftedThreeSection X)) h
  simpa only [degreeTwoClass, degreeTwoComplex, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using hs

/-- Degree two: a genuine doubling sheaf map is sent through the actual derived and vertical maps. -/
theorem degreeTwo_doubling :
    Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 2 (liftedIntegralCoefficient X)).hom
      (smallEtaleCanonicalVerticalTruncationMap X (degreeTwoComplex X) 2 2
        ((H 2).map (RΓ.map (DerivedCategory.Q.map
          ((CochainComplex.singleFunctor Sh 2).map
            ((2 : ℤ) • 𝟙 (liftedIntegralCoefficient X))))) (degreeTwoClass X))) =
      (2 : ℤ) • liftedThreeSection X := by
  have h := smallEtaleCanonicalCochainSingleUnit_coefficient X 2
    ((2 : ℤ) • 𝟙 (liftedIntegralCoefficient X))
  have hs := congrArg
    (fun f : Γ.obj (liftedIntegralCoefficient X) ⟶ Γ.obj (liftedIntegralCoefficient X) =>
      f (liftedThreeSection X)) h
  simpa [degreeTwoClass, degreeTwoComplex, ConcreteCategory.comp_apply,
    Functor.map_zsmul, Functor.map_id, AddCommGrpCat.hom_zsmul] using hs

/-- Degree three: the negative coefficient map is retained, including its sign. -/
theorem degreeThree_negation :
    Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 3 (liftedIntegralCoefficient X)).hom
      (smallEtaleCanonicalVerticalTruncationMap X (degreeThreeComplex X) 3 3
        ((H 3).map (RΓ.map (DerivedCategory.Q.map
          ((CochainComplex.singleFunctor Sh 3).map
            (-𝟙 (liftedIntegralCoefficient X))))) (degreeThreeClass X))) =
      -liftedThreeSection X := by
  have h := smallEtaleCanonicalCochainSingleUnit_coefficient X 3 (-𝟙 (liftedIntegralCoefficient X))
  have hs := congrArg
    (fun f : Γ.obj (liftedIntegralCoefficient X) ⟶ Γ.obj (liftedIntegralCoefficient X) =>
      f (liftedThreeSection X)) h
  simpa [degreeThreeClass, degreeThreeComplex, ConcreteCategory.comp_apply,
    Functor.map_neg, Functor.map_id, AddCommGrpCat.hom_neg] using hs

/-- Degree three: the exact inverse-single-sheaf formula is typed on the actual small étale site. -/
example (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] :
    smallEtaleCanonicalVerticalTruncationMap X K b 3 =
      smallEtaleCanonicalTruncationHomologyMap X K 3 ≫
        (smallEtaleCanonicalSingleToTruncationHomologyIso X K 3).inv ≫
          (smallEtaleCanonicalSingleHomologyIso X (K.homology 3) 3).hom :=
  smallEtaleCanonicalVerticalTruncationMap_single_formula X K b 3

/-- Degree two: actual derived/cohomology-sheaf naturality has no projectivity hypothesis. -/
example {K L : CochainComplex Sh ℤ} (f : K ⟶ L) (b c : ℤ) [K.IsGE b] [L.IsGE c] :
    (H 2).map (RΓ.map (DerivedCategory.Q.map f)) ≫ smallEtaleCanonicalVerticalTruncationMap X L c 2 =
      smallEtaleCanonicalVerticalTruncationMap X K b 2 ≫ Γ.map (homologyMap f 2) :=
  smallEtaleCanonicalVerticalTruncationMap_naturality X f b c 2

end MathlibExtTest.SmallEtaleVerticalTruncationMap
