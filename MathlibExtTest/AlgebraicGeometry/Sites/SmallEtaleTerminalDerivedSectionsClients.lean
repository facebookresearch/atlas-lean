/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleTerminalDerivedSectionsComparison
public import MathlibExtTest.AlgebraicGeometry.Sites.SmallEtaleVerticalTruncationMapClients

/-!
# The actual degree-three class at the bounded terminal-sections target

This imports the original constant-integral small étale client. Its
actual degree-three class is mapped by the earned comparison into the
bounded right-derived functor of sections at `X → X`. The vertical map
recovers the same literal section, and the actual negative coefficient
map on the bounded derived input retains its sign.

The final client types the native bounded derived-unit equation in degree
two. No spectral-sequence edge or identification of all global sections
with the integers is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open AlgebraicGeometry.Scheme.DerivedSections
open MathlibExtTest.SmallEtaleVerticalTruncationMap

namespace MathlibExtTest.SmallEtaleTerminalDerivedSections

universe u w vR vAb

variable (X : AlgebraicGeometry.Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "HP" => DerivedCategory.Plus.homologyFunctor Ab
local notation "Σ" => (sheafSections X.smallEtaleTopology Ab).obj (op (smallEtaleIdentityObject X))
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The original actual class, transported to the native bounded terminal-sections target. -/
def degreeThreeTerminalClass :
    (HP 3).obj (Σ.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus (degreeThreeComplex X) 3)) :=
  (smallEtaleCanonicalToTerminalSectionsPlusIso X (degreeThreeComplex X) 3 3).hom (degreeThreeClass X)

private theorem terminal_vertical_apply (z : (H 3).obj (RΓ.obj (DerivedCategory.Q.obj (degreeThreeComplex X)))) :
    smallEtaleTerminalSectionsVerticalMap X (degreeThreeComplex X) 3 3
        ((smallEtaleCanonicalToTerminalSectionsPlusIso X (degreeThreeComplex X) 3 3).hom z) =
      smallEtaleCanonicalVerticalTruncationMap X (degreeThreeComplex X) 3 3 z := by
  have h := smallEtaleTerminalSectionsVerticalMap_canonical_transport X (degreeThreeComplex X) 3 3
  simpa only [ConcreteCategory.comp_apply] using congrArg (fun f => f z) h

/-- The actual degree-three bounded-target class recovers the original constant section. -/
theorem degreeThree_terminal_unit :
    Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 3 (liftedIntegralCoefficient X)).hom
        (smallEtaleTerminalSectionsVerticalMap X (degreeThreeComplex X) 3 3 (degreeThreeTerminalClass X)) =
      liftedThreeSection X := by
  rw [degreeThreeTerminalClass, terminal_vertical_apply]
  have h := smallEtaleCanonicalCochainSingleUnit_vertical X (liftedIntegralCoefficient X) 3
  simpa only [degreeThreeComplex, degreeThreeClass, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using congrArg (fun f => f (liftedThreeSection X)) h

/-- The actual negative coefficient map on the bounded derived input retains its sign after transport. -/
theorem degreeThree_terminal_negation :
    Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 3 (liftedIntegralCoefficient X)).hom
      (smallEtaleTerminalSectionsVerticalMap X (degreeThreeComplex X) 3 3
        ((HP 3).map (Σ.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap
          ((CochainComplex.singleFunctor Sh 3).map (-𝟙 (liftedIntegralCoefficient X))) 3 3))
            (degreeThreeTerminalClass X))) = -liftedThreeSection X := by
  let f := (CochainComplex.singleFunctor Sh 3).map (-𝟙 (liftedIntegralCoefficient X))
  have h := smallEtaleCanonicalToTerminalSectionsPlusIso_naturality X f 3 3 3
  have hc := congrArg (fun g => g (degreeThreeClass X)) h
  simp only [ConcreteCategory.comp_apply] at hc
  change Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 3 (liftedIntegralCoefficient X)).hom
    (smallEtaleTerminalSectionsVerticalMap X (degreeThreeComplex X) 3 3
      ((HP 3).map (Σ.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f 3 3))
        ((smallEtaleCanonicalToTerminalSectionsPlusIso X (degreeThreeComplex X) 3 3).hom
          (degreeThreeClass X)))) = _
  rw [← hc, terminal_vertical_apply]
  exact degreeThree_negation X

/-- Degree two: the comparison retains the literal native bounded derived unit. -/
example (K : CochainComplex.Plus Sh) (b : ℤ) [K.obj.IsGE b] :
    Γ.canonicalCochainCohomologyUnit K.obj 2 ≫
        (smallEtaleCanonicalToTerminalSectionsPlusIso X K.obj b 2).hom =
      homologyMap (((smallEtaleGlobalSectionsIdentityIso X).hom.mapHomologicalComplex
          (ComplexShape.up ℤ)).app K.obj) 2 ≫
        Σ.rightDerivedFunctorPlusNativeCohomologyUnit K 2 :=
  smallEtaleCanonicalToTerminalSectionsPlusIso_native_unit X K b 2

end MathlibExtTest.SmallEtaleTerminalDerivedSections
