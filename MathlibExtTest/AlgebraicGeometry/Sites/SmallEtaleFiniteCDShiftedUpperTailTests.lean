/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteCDShiftedUpperTail

/-!
# Literal d3/d4 shifted-tail object, unit and map clients

Every original input is unrestricted below. The finite-CD hypothesis concerns
all abelian sheaves on the actual small étale site. The shift occurs first,
the smart truncation second, and every model is the actual canonical factory
model of that same input. Degree three at dimension four is used only for
its actual model-map square, with no degree-three vanishing claim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.SmallEtaleFiniteCDShiftedUpperTail

variable (X : AlgebraicGeometry.Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "Γc" => Γ.mapHomologicalComplex (.up ℤ)
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "κ" => CochainComplex.functorialKInjectiveResolution Sh
local notation "T" => CochainComplex.shiftedUpperTruncationFunctor Sh 2 (-1)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The cochain input represents the literal derived shift-first truncation. -/
example (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)) ≅
      (DerivedCategory.TStructure.t.truncLE (-1)).obj ((DerivedCategory.Q.obj A)⟦(2 : ℤ)⟧) :=
  smallEtaleP264LowerTailObjectComparison.{u, w} X A

/-- The object comparison retains the literal original tail inclusion. -/
example (A : CochainComplex Sh ℤ) :
    (smallEtaleP264LowerTailObjectComparison.{u, w} X A).hom ≫
        (DerivedCategory.TStructure.t.truncLEι (-1)).app
          ((DerivedCategory.Q.obj A)⟦(2 : ℤ)⟧) =
      DerivedCategory.Q.map ((A⟦(2 : ℤ)⟧).ιTruncLE (-1)) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app A :=
  CochainComplex.shiftedUpperTruncationDerivedIso_inclusion A 2 (-1)

/-- The actual coefficient image of the actual canonical factory unit gives the actual RΓ unit. -/
example (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.map (Γc.map (κ.unit.app ((A⟦(2 : ℤ)⟧).truncLE (-1)))) ≫
        (smallEtaleP264LowerTailDerivedModelIso.{u, w} X A).hom =
      smallEtaleP264LowerTailComplexUnit.{u, w} X A :=
  smallEtaleP264LowerTailDerivedModelIso_unit.{u, w} X A

/-- The literal mapped factory lift reads the same canonical derived input map. -/
example {A B : CochainComplex Sh ℤ} (f : A ⟶ B) :
    DerivedCategory.Q.map (Γc.map (κ.functor.map (CochainComplex.truncLEMap
        ((shiftFunctor (CochainComplex Sh ℤ) (2 : ℤ)).map f) (-1)))) ≫
        (smallEtaleP264LowerTailDerivedModelIso.{u, w} X B).hom =
      (smallEtaleP264LowerTailDerivedModelIso.{u, w} X A).hom ≫
        RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
          ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map (DerivedCategory.Q.map f))) :=
  smallEtaleP264LowerTailDerivedModelIso_naturality.{u, w} X f

/-- At d3, both values and both actual induced maps vanish on the same literal input. -/
example {A B : DerivedCategory Sh} (f : A ⟶ B) (hΓ : Γ.RightDerivedVanishingAbove 3) :
    IsZero ((H 3).obj (RΓ.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj
      (A⟦(2 : ℤ)⟧)))) ∧
      IsZero ((H 4).obj (RΓ.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj
        (A⟦(2 : ℤ)⟧)))) ∧
      (H 3).map (RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
        ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) = 0 ∧
      (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
        ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) = 0 := by
  have hv := smallEtaleP264_shiftTwo_truncNegOne_dimensionThree.{u, w} X A 3 le_rfl hΓ
  have hm := smallEtaleP264LowerTailMap_dimensionThree.{u, w} X f 3 le_rfl hΓ
  exact ⟨hv.1, hv.2, hm.1, hm.2⟩

/-- At d4, degree four of the value and of the actual induced map vanish. -/
example {A B : DerivedCategory Sh} (f : A ⟶ B) (hΓ : Γ.RightDerivedVanishingAbove 4) :
    IsZero ((H 4).obj (RΓ.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj
      (A⟦(2 : ℤ)⟧)))) ∧
      (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
        ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) = 0 := by
  exact ⟨smallEtaleP264_shiftTwo_truncNegOne_dimensionFour.{u, w} X A 4 le_rfl hΓ,
    smallEtaleP264LowerTailMap_dimensionFour.{u, w} X f 4 le_rfl hΓ⟩

/-- At d3, the actual tail-to-shifted-object inclusion has zero degrees three and four. -/
example (A : DerivedCategory Sh) (hΓ : Γ.RightDerivedVanishingAbove 3) :
    (H 3).map (RΓ.map ((DerivedCategory.TStructure.t.truncLEι (-1)).app (A⟦(2 : ℤ)⟧))) = 0 ∧
      (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLEι (-1)).app (A⟦(2 : ℤ)⟧))) = 0 :=
  smallEtaleP264LowerTailInclusion_dimensionThree.{u, w} X A 3 le_rfl hΓ

/-- At d4, the actual inclusion gives degree-four vanishing without an extra degree-three claim. -/
example (A : DerivedCategory Sh) (hΓ : Γ.RightDerivedVanishingAbove 4) :
    (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLEι (-1)).app (A⟦(2 : ℤ)⟧))) = 0 :=
  smallEtaleP264LowerTailInclusion_dimensionFour.{u, w} X A 4 le_rfl hΓ

/-- At d3, the same actual unbounded models and their actual coefficient maps vanish. -/
example {A B : CochainComplex Sh ℤ} (f : A ⟶ B) (hΓ : Γ.RightDerivedVanishingAbove 3) :
    IsZero ((Γc.obj (κ.functor.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))).homology 3) ∧
      IsZero ((Γc.obj (κ.functor.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))).homology 4) ∧
      HomologicalComplex.homologyMap (Γc.map (κ.functor.map (T.map f))) 3 = 0 ∧
      HomologicalComplex.homologyMap (Γc.map (κ.functor.map (T.map f))) 4 = 0 := by
  have hv := smallEtaleP264LowerTailModel_dimensionThree.{u, w} X A 3 le_rfl hΓ
  exact ⟨hv.1, hv.2,
    Γ.canonicalShiftedUpperTailModelMap_zero_above κ f 2 (-1) 3 hΓ 3 (by decide),
    Γ.canonicalShiftedUpperTailModelMap_zero_above κ f 2 (-1) 3 hΓ 4 (by decide)⟩

/-- At d4, the actual model value and its actual inclusion map have zero degree four. -/
example (A : CochainComplex Sh ℤ) (hΓ : Γ.RightDerivedVanishingAbove 4) :
    IsZero ((Γc.obj (κ.functor.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))).homology 4) ∧
      HomologicalComplex.homologyMap
        (Γc.map (κ.functor.map ((A⟦(2 : ℤ)⟧).ιTruncLE (-1)))) 4 = 0 := by
  exact ⟨smallEtaleP264LowerTailModel_dimensionFour.{u, w} X A 4 le_rfl hΓ,
    Γ.canonicalShiftedUpperTailModelInclusion_zero_above κ A 2 (-1) 4 hΓ 4 (by decide)⟩

/-- The actual model and coefficient units retain the tail-inclusion square in degree three. -/
example (A : CochainComplex Sh ℤ) :
    HomologicalComplex.homologyMap (Γc.map ((A⟦(2 : ℤ)⟧).ιTruncLE (-1))) 3 ≫
        Γ.canonicalShiftedCochainCohomologyUnit A 2 3 =
      Γ.canonicalShiftedUpperTailCohomologyUnit A 2 (-1) 3 ≫
        (H 3).map (Γ.canonicalShiftedUpperTailInclusion (DerivedCategory.Q.obj A) 2 (-1)) :=
  Γ.canonicalShiftedUpperTailCohomologyUnit_inclusion κ A 2 (-1) 3

/-- At d4, degree three retains its actual model-map square while degree four alone vanishes. -/
example {A B : CochainComplex Sh ℤ} (f : A ⟶ B) (hΓ : Γ.RightDerivedVanishingAbove 4) :
    (HomologicalComplex.homologyMap (Γc.map (κ.functor.map (T.map f))) 3 ≫
        (Γ.canonicalShiftedUpperTailModelCohomologyIso κ B 2 (-1) 3).hom =
      (Γ.canonicalShiftedUpperTailModelCohomologyIso κ A 2 (-1) 3).hom ≫
        (H 3).map ((Γ.canonicalShiftedUpperTailFunctor 2 (-1)).map (DerivedCategory.Q.map f))) ∧
      IsZero ((H 4).obj ((Γ.canonicalShiftedUpperTailFunctor 2 (-1)).obj
        (DerivedCategory.Q.obj A))) := by
  exact ⟨Γ.canonicalShiftedUpperTailModelCohomologyIso_naturality κ f 2 (-1) 3,
    Γ.canonicalShiftedUpperTail_isZero_above (DerivedCategory.Q.obj A)
      2 (-1) 4 hΓ 4 (by decide)⟩

end MathlibExtTest.SmallEtaleFiniteCDShiftedUpperTail
