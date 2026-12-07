/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteCDShiftedTailSequence

/-!
# Map clients for shifted finite-CD exact comparisons

These clients retain arbitrary input morphisms and additive coefficient
transformations. The bounded client compares the actual native boundary with
the total boundary. The small étale clients distinguish the d≤3 comparison
from the d≤4 degree-three epimorphism, with external estimates kept explicit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wG wC uD vD wD u w vR vAb

open CategoryTheory CategoryTheory.Limits

namespace ShiftedTailSequenceGeneralClients

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

local notation "H" => DerivedCategory.homologyFunctor D
local notation "t" => DerivedCategory.TStructure.t (C := C)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

-- The original derived map preserves the native boundary from degree three to four.
example {A B : DerivedCategory C} (f : A ⟶ B) :
    (H 3).map (RF.map ((t.truncGE 0).map
        ((shiftFunctor (DerivedCategory C) (2 : ℤ)).map f))) ≫
        RF.shiftedTruncationConnecting B 2 (-1) 3 =
      RF.shiftedTruncationConnecting A 2 (-1) 3 ≫
        (H 4).map (RF.map ((t.truncLE (-1)).map
          ((shiftFunctor (DerivedCategory C) (2 : ℤ)).map f))) :=
  RF.shiftedTruncationConnecting_naturality f 2 (-1) 3

-- Two additive coefficient functors retain the same native shift on the boundary.
example (τ : F ⟶ G) (A : DerivedCategory C) :
    (H 3).map (τ.canonicalTotalRightDerivedCoefficientMap.app
        ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧))) ≫ RG.shiftedTruncationConnecting A 2 (-1) 3 =
      RF.shiftedTruncationConnecting A 2 (-1) 3 ≫
        (H 4).map (τ.canonicalTotalRightDerivedCoefficientMap.app
          ((t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧))) :=
  Functor.canonicalShiftedTruncationConnecting_coefficient_naturality τ A 2 (-1) 3

-- The literal cochain units are coefficient-natural without exactness of F or G.
example (τ : F ⟶ G) (A : CochainComplex C ℤ) :
    DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app
        ((A⟦(2 : ℤ)⟧).truncLE (-1))) ≫ G.canonicalShiftedUpperTailComplexUnit A 2 (-1) =
      F.canonicalShiftedUpperTailComplexUnit A 2 (-1) ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app
          ((t.truncLE (-1)).obj ((DerivedCategory.Q.obj A)⟦(2 : ℤ)⟧)) :=
  τ.canonicalShiftedUpperTailComplexUnit_coefficient_naturality A 2 (-1)

-- A genuinely bounded input computes the same actual degree-three boundary.
example (A : DerivedCategory.Plus C) :
    (H 3).map (F.rightDerivedFunctorPlusTotalIso.hom.app
        (DerivedCategory.Plus.shiftedTruncationUpper A 2 (-1))) ≫
        RF.shiftedTruncationConnecting A.obj 2 (-1) 3 =
      DerivedCategory.HomologySequence.δ (F.boundedShiftedTruncationTriangle A 2 (-1))
        3 4 (by decide) ≫
        (H 4).map (F.rightDerivedFunctorPlusTotalIso.hom.app
          (DerivedCategory.Plus.shiftedTruncationTail A 2 (-1))) :=
  F.boundedShiftedTruncationConnecting_total_square A 2 (-1) 3

-- The actual bounded projection inherits degree-four comparison from the same finite-CD estimate.
example (A : DerivedCategory.Plus C) (hF : F.RightDerivedVanishingAbove 4) :
    IsIso ((H 4).map ((DerivedCategory.Plus.ι (C := D)).map
      (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.shiftedTruncationProjection A 2 (-1))))) :=
  F.boundedShiftedTruncationProjection_isIso A 2 (-1) 4 hF 4 (by decide)

-- Independently earned coefficient estimates preserve the actual degree-four comparison.
example (τ : F ⟶ G) (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 3) (hG : G.RightDerivedVanishingAbove 4) :
    (H 4).map (τ.canonicalTotalRightDerivedCoefficientMap.app (A⟦(2 : ℤ)⟧)) ≫
        (G.canonicalShiftedTruncationProjectionIso A 2 (-1) 4 hG 4 (by decide)).hom =
      (F.canonicalShiftedTruncationProjectionIso A 2 (-1) 3 hF 4 (by decide)).hom ≫
        (H 4).map (τ.canonicalTotalRightDerivedCoefficientMap.app
          ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧))) :=
  Functor.canonicalShiftedTruncationProjectionIso_coefficient_naturality τ
    A 2 (-1) 3 4 hF hG 4 (by decide) (by decide)

end ShiftedTailSequenceGeneralClients

namespace SmallEtaleShiftedTailSequenceClients

open AlgebraicGeometry
open Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "t" => DerivedCategory.TStructure.t (C := Sh)
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

-- The degree-three and degree-four projections are compared under exactly d≤3.
example (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 3) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsIso ((H 3).map (smallEtaleP264TailProjection.{u, w} X A)) ∧
      IsIso ((H 4).map (smallEtaleP264TailProjection.{u, w} X A)) :=
  smallEtaleP264TailProjection_dimensionThree.{u, w} X A d hd hΓ

-- At d≤4 the actual degree-three projection is epimorphic.
example (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    Epi ((H 3).map (smallEtaleP264TailProjection.{u, w} X A)) :=
  smallEtaleP264TailProjection_dimensionFour_degreeThree_epi.{u, w} X A d hd hΓ

-- Its degree-three boundary vanishes into the earned degree-four tail group.
example (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    smallEtaleP264TailBoundary.{u, w} X A 3 = 0 :=
  smallEtaleP264TailBoundary_dimensionFour_degreeThree_zero.{u, w} X A d hd hΓ

-- A derived coefficient-complex map commutes with the earned degree-four comparison.
example {A B : DerivedCategory Sh} (f : A ⟶ B) (d : ℕ) (hd : d ≤ 4)
    (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 4).map (RΓ.map ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f)) ≫
        (smallEtaleP264TailComparison_four.{u, w} X B d hd hΓ).hom =
      (smallEtaleP264TailComparison_four.{u, w} X A d hd hΓ).hom ≫
        (H 4).map (RΓ.map ((t.truncGE 0).map
          ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) :=
  smallEtaleP264TailComparison_four_naturality.{u, w} X f d hd hΓ

-- Another additive coefficient functor receives the same original cochain unit.
example (G : Sh ⥤ Ab) [G.Additive] (τ : Γ ⟶ G) (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app
        ((A⟦(2 : ℤ)⟧).truncLE (-1))) ≫ G.canonicalShiftedUpperTailComplexUnit A 2 (-1) =
      smallEtaleP264LowerTailComplexUnit.{u, w} X A ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app
          (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X (DerivedCategory.Q.obj A)) :=
  smallEtaleP264TailComplexUnit_coefficient_naturality.{u, w} X G τ A

end SmallEtaleShiftedTailSequenceClients
