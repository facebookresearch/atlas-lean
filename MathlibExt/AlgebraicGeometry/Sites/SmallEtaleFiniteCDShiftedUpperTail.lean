/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCDUpperTailMaps
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteCanonicalAmplitude

/-!
# Literal finite-CD maps for τ≤−1(A[2]) on the small étale site

The shift by two is inside the smart truncation. The source category consists
of arbitrary abelian small étale sheaves, with independent scheme, coefficient
and derived-localization universes. The original complex may be unbounded below.

The actual cochain object, factory model and coefficient unit agree with the
literal native derived upper tail. Uniform ordinary global-sections dimension
at most three gives vanishing in degrees three and four; dimension at most four
gives degree four. The induced maps and tail inclusions are those same actual maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "Γc" => Γ.mapHomologicalComplex (.up ℤ)
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "κ" => CochainComplex.functorialKInjectiveResolution Sh

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The actual cochain shift-then-truncation represents the original literal derived input. -/
abbrev smallEtaleP264LowerTailObjectComparison (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)) ≅
      smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X (DerivedCategory.Q.obj A) :=
  CochainComplex.shiftedUpperTruncationDerivedIso A 2 (-1)

/-- The actual canonical complex unit lands in the same literal P264 derived value. -/
abbrev smallEtaleP264LowerTailComplexUnit (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.obj (Γc.obj ((A⟦(2 : ℤ)⟧).truncLE (-1))) ⟶
      RΓ.obj (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X (DerivedCategory.Q.obj A)) :=
  Γ.canonicalShiftedUpperTailComplexUnit A 2 (-1)

/-- The existing actual canonical factory computes that same literal derived value. -/
abbrev smallEtaleP264LowerTailDerivedModelIso (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.obj (Γc.obj (κ.functor.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))) ≅
      RΓ.obj (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X (DerivedCategory.Q.obj A)) :=
  Γ.canonicalShiftedUpperTailDerivedModelIso κ A 2 (-1)

/-- The coefficient image of the actual factory unit is the original canonical unit. -/
@[reassoc]
theorem smallEtaleP264LowerTailDerivedModelIso_unit (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.map (Γc.map (κ.unit.app ((A⟦(2 : ℤ)⟧).truncLE (-1)))) ≫
        (smallEtaleP264LowerTailDerivedModelIso.{u, w} X A).hom =
      smallEtaleP264LowerTailComplexUnit.{u, w} X A :=
  Γ.canonicalShiftedUpperTailDerivedModelIso_unit κ A 2 (-1)

/-- The same actual shifted, truncated coefficient map preserves the original canonical units. -/
@[reassoc]
theorem smallEtaleP264LowerTailComplexUnit_naturality
    {A B : CochainComplex Sh ℤ} (f : A ⟶ B) :
    DerivedCategory.Q.map (Γc.map (CochainComplex.truncLEMap
        ((shiftFunctor (CochainComplex Sh ℤ) (2 : ℤ)).map f) (-1))) ≫
        smallEtaleP264LowerTailComplexUnit.{u, w} X B =
      smallEtaleP264LowerTailComplexUnit.{u, w} X A ≫
        RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
          ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map (DerivedCategory.Q.map f))) :=
  Γ.canonicalShiftedUpperTailComplexUnit_naturality f 2 (-1)

/-- The actual factory lift of that original map computes the same canonical derived map. -/
@[reassoc]
theorem smallEtaleP264LowerTailDerivedModelIso_naturality
    {A B : CochainComplex Sh ℤ} (f : A ⟶ B) :
    DerivedCategory.Q.map (Γc.map (κ.functor.map (CochainComplex.truncLEMap
        ((shiftFunctor (CochainComplex Sh ℤ) (2 : ℤ)).map f) (-1)))) ≫
        (smallEtaleP264LowerTailDerivedModelIso.{u, w} X B).hom =
      (smallEtaleP264LowerTailDerivedModelIso.{u, w} X A).hom ≫
        RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
          ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map (DerivedCategory.Q.map f))) :=
  Γ.canonicalShiftedUpperTailDerivedModelIso_naturality κ f 2 (-1)

/-- Dimension at most three annihilates the actual derived tail maps in degrees three and four. -/
theorem smallEtaleP264LowerTailMap_dimensionThree
    {A B : DerivedCategory Sh} (f : A ⟶ B) (d : ℕ) (hd : d ≤ 3)
    (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 3).map (RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
      ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) = 0 ∧
      (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
        ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) = 0 := by
  exact ⟨Γ.canonicalShiftedUpperTail_map_zero_above f 2 (-1) 3 (hΓ.mono hd) 3 (by decide),
    Γ.canonicalShiftedUpperTail_map_zero_above f 2 (-1) 3 (hΓ.mono hd) 4 (by decide)⟩

/-- Dimension at most four annihilates degree four of the same actual derived tail map. -/
theorem smallEtaleP264LowerTailMap_dimensionFour
    {A B : DerivedCategory Sh} (f : A ⟶ B) (d : ℕ) (hd : d ≤ 4)
    (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLE (-1)).map
      ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) = 0 :=
  Γ.canonicalShiftedUpperTail_map_zero_above f 2 (-1) 4 (hΓ.mono hd) 4 (by decide)

/-- The actual map from the tail into RΓ(A[2]) has zero source cohomology in both d3 degrees. -/
theorem smallEtaleP264LowerTailInclusion_dimensionThree
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 3) (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 3).map (RΓ.map ((DerivedCategory.TStructure.t.truncLEι (-1)).app (A⟦(2 : ℤ)⟧))) = 0 ∧
      (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLEι (-1)).app (A⟦(2 : ℤ)⟧))) = 0 := by
  exact ⟨Γ.canonicalShiftedUpperTail_inclusion_zero_above A 2 (-1) 3
      (hΓ.mono hd) 3 (by decide),
    Γ.canonicalShiftedUpperTail_inclusion_zero_above A 2 (-1) 3
      (hΓ.mono hd) 4 (by decide)⟩

/-- At dimension four the same actual tail inclusion has zero degree four. -/
theorem smallEtaleP264LowerTailInclusion_dimensionFour
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 4).map (RΓ.map ((DerivedCategory.TStructure.t.truncLEι (-1)).app (A⟦(2 : ℤ)⟧))) = 0 :=
  Γ.canonicalShiftedUpperTail_inclusion_zero_above A 2 (-1) 4 (hΓ.mono hd) 4 (by decide)

/-- The actual unbounded canonical factory model has the same d3 coefficient vanishing. -/
theorem smallEtaleP264LowerTailModel_dimensionThree
    (A : CochainComplex Sh ℤ) (d : ℕ) (hd : d ≤ 3) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((Γc.obj (κ.functor.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))).homology 3) ∧
      IsZero ((Γc.obj (κ.functor.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))).homology 4) := by
  exact ⟨Γ.canonicalShiftedUpperTailModel_isZero_above κ A 2 (-1) 3
      (hΓ.mono hd) 3 (by decide),
    Γ.canonicalShiftedUpperTailModel_isZero_above κ A 2 (-1) 3
      (hΓ.mono hd) 4 (by decide)⟩

/-- Dimension four gives degree four on that same actual model. -/
theorem smallEtaleP264LowerTailModel_dimensionFour
    (A : CochainComplex Sh ℤ) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((Γc.obj (κ.functor.obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))).homology 4) :=
  Γ.canonicalShiftedUpperTailModel_isZero_above κ A 2 (-1) 4 (hΓ.mono hd) 4 (by decide)

end AlgebraicGeometry.Scheme.DerivedSections
