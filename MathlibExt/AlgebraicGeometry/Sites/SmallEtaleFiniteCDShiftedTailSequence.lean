/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedShiftedTruncationSequenceComparison
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteCDShiftedUpperTail

/-!
# The shifted finite-CD truncation sequence for small étale derived sections

The literal input is `τ≤−1(A[2])`: the shift precedes truncation. Its actual
inclusion into `A[2]`, projection to `τ≥0(A[2])` and connecting homomorphism
form the native homology sequence after canonical total derived sections.

An external finite-CD estimate on the actual global-sections functor earns the
required tail bounds. Dimension at most three gives comparison in degrees
three and four. Dimension at most four gives comparison in degree four and
surjectivity in degree three. Coefficient changes preserve the sequence and
units; estimates for two different coefficient functors are stated separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "t" => DerivedCategory.TStructure.t (C := Sh)
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The actual mapped triangle of the shift-first, cut-minus-one input. -/
abbrev smallEtaleP264ShiftedTailTriangle (A : DerivedCategory Sh) :
    Triangle (DerivedCategory Ab) :=
  RΓ.shiftedTruncationTriangle A 2 (-1)

/-- The original projection from canonical RΓ(A[2]) to canonical RΓ(τ≥0(A[2])). -/
abbrev smallEtaleP264TailProjection (A : DerivedCategory Sh) :
    RΓ.obj (A⟦(2 : ℤ)⟧) ⟶ RΓ.obj ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧)) :=
  RΓ.shiftedTruncationProjection A 2 (-1)

/-- The native boundary lands in the next degree of the same literal lower tail. -/
abbrev smallEtaleP264TailBoundary (A : DerivedCategory Sh) (n : ℤ) :
    (H n).obj (RΓ.obj ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧))) ⟶
      (H (n + 1)).obj (RΓ.obj
        (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X A)) :=
  RΓ.shiftedTruncationConnecting A 2 (-1) n

/-- Exactness at canonical derived sections of the shifted original input. -/
theorem smallEtaleP264TailSequence_exact_at_middle (A : DerivedCategory Sh) (n : ℤ) :
    (ShortComplex.mk
      ((H n).map (Γ.canonicalShiftedUpperTailInclusion A 2 (-1)))
      ((H n).map (smallEtaleP264TailProjection.{u, w} X A))
      (RΓ.shiftedTruncation_injection_projection_zero A 2 (-1) n)).Exact :=
  RΓ.shiftedTruncation_exact_at_middle A 2 (-1) n

/-- Exactness at canonical derived sections of the complementary lower truncation. -/
theorem smallEtaleP264TailSequence_exact_at_upper (A : DerivedCategory Sh) (n : ℤ) :
    (ShortComplex.mk ((H n).map (smallEtaleP264TailProjection.{u, w} X A))
      (smallEtaleP264TailBoundary.{u, w} X A n)
      (RΓ.shiftedTruncation_projection_connecting_zero A 2 (-1) n)).Exact :=
  RΓ.shiftedTruncation_exact_at_upper A 2 (-1) n

/-- Exactness at the next cohomology of the literal shifted upper truncation. -/
theorem smallEtaleP264TailSequence_exact_at_next_tail (A : DerivedCategory Sh) (n : ℤ) :
    (ShortComplex.mk (smallEtaleP264TailBoundary.{u, w} X A n)
      ((H (n + 1)).map (Γ.canonicalShiftedUpperTailInclusion A 2 (-1)))
      (RΓ.shiftedTruncation_connecting_injection_zero A 2 (-1) n)).Exact :=
  RΓ.shiftedTruncation_exact_at_next_tail A 2 (-1) n

/-- The actual coefficient-complex map retains the same boundary homomorphism. -/
@[reassoc]
theorem smallEtaleP264TailBoundary_naturality {A B : DerivedCategory Sh} (f : A ⟶ B)
    (n : ℤ) :
    (H n).map (RΓ.map ((t.truncGE 0).map
        ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) ≫
        smallEtaleP264TailBoundary.{u, w} X B n =
      smallEtaleP264TailBoundary.{u, w} X A n ≫
        (H (n + 1)).map (RΓ.map ((t.truncLE (-1)).map
          ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) :=
  RΓ.shiftedTruncationConnecting_naturality f 2 (-1) n

/-- Under the explicit d≤3 estimate the original degree-three and degree-four projections are isos. -/
theorem smallEtaleP264TailProjection_dimensionThree
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 3) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsIso ((H 3).map (smallEtaleP264TailProjection.{u, w} X A)) ∧
      IsIso ((H 4).map (smallEtaleP264TailProjection.{u, w} X A)) :=
  Γ.canonicalShiftTwoTruncNegOneProjection_dimensionThree A d hd hΓ

/-- The degree-three comparison is computed from the original projection and d≤3. -/
abbrev smallEtaleP264TailComparison_three
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 3) (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 3).obj (RΓ.obj (A⟦(2 : ℤ)⟧)) ≅
      (H 3).obj (RΓ.obj ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧))) :=
  Γ.canonicalShiftedTruncationProjectionIso A 2 (-1) 3 (hΓ.mono hd) 3 (by decide)

/-- The degree-four comparison uses exactly the explicit d≤4 estimate. -/
abbrev smallEtaleP264TailComparison_four
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 4).obj (RΓ.obj (A⟦(2 : ℤ)⟧)) ≅
      (H 4).obj (RΓ.obj ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧))) :=
  Γ.canonicalShiftedTruncationProjectionIso A 2 (-1) 4 (hΓ.mono hd) 4 (by decide)

/-- At d≤4 the degree-three boundary has zero target in degree four of the tail. -/
theorem smallEtaleP264TailBoundary_dimensionFour_degreeThree_zero
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    smallEtaleP264TailBoundary.{u, w} X A 3 = 0 :=
  Γ.canonicalShiftedTruncationConnecting_zero_above A 2 (-1) 4
    (hΓ.mono hd) 3 (by decide)

/-- Exactness gives the degree-three epimorphism with the d≤4 hypotheses. -/
theorem smallEtaleP264TailProjection_dimensionFour_degreeThree_epi
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    Epi ((H 3).map (smallEtaleP264TailProjection.{u, w} X A)) :=
  Γ.canonicalShiftTwoTruncNegOneProjection_dimensionFour_degreeThree_epi A d hd hΓ

/-- The degree-four comparison is natural in the original input, including arbitrary derived maps. -/
@[reassoc]
theorem smallEtaleP264TailComparison_four_naturality
    {A B : DerivedCategory Sh} (f : A ⟶ B) (d : ℕ) (hd : d ≤ 4)
    (hΓ : Γ.RightDerivedVanishingAbove d) :
    (H 4).map (RΓ.map ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f)) ≫
        (smallEtaleP264TailComparison_four.{u, w} X B d hd hΓ).hom =
      (smallEtaleP264TailComparison_four.{u, w} X A d hd hΓ).hom ≫
        (H 4).map (RΓ.map ((t.truncGE 0).map
          ((shiftFunctor (DerivedCategory Sh) (2 : ℤ)).map f))) :=
  Γ.canonicalShiftedTruncationProjectionIso_naturality f 2 (-1) 4
    (hΓ.mono hd) 4 (by decide)

variable (G : Sh ⥤ Ab) [G.Additive] (τ : Γ ⟶ G)

local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

/-- An actual additive coefficient transformation preserves the literal boundary. -/
@[reassoc]
theorem smallEtaleP264TailBoundary_coefficient_naturality
    (A : DerivedCategory Sh) (n : ℤ) :
    (H n).map (τ.canonicalTotalRightDerivedCoefficientMap.app
        ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧))) ≫ RG.shiftedTruncationConnecting A 2 (-1) n =
      smallEtaleP264TailBoundary.{u, w} X A n ≫
        (H (n + 1)).map (τ.canonicalTotalRightDerivedCoefficientMap.app
          (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X A)) :=
  Functor.canonicalShiftedTruncationConnecting_coefficient_naturality τ A 2 (-1) n

/-- Coefficient naturality keeps the actual shift-first cochain units on both sides. -/
@[reassoc]
theorem smallEtaleP264TailComplexUnit_coefficient_naturality
    (A : CochainComplex Sh ℤ) :
    DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app
        ((A⟦(2 : ℤ)⟧).truncLE (-1))) ≫ G.canonicalShiftedUpperTailComplexUnit A 2 (-1) =
      smallEtaleP264LowerTailComplexUnit.{u, w} X A ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app
          (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X (DerivedCategory.Q.obj A)) :=
  τ.canonicalShiftedUpperTailComplexUnit_coefficient_naturality A 2 (-1)

/-- Independently stated estimates earn the degree-four comparison for each coefficient functor. -/
@[reassoc]
theorem smallEtaleP264TailComparison_four_coefficient_naturality
    (A : DerivedCategory Sh) (d e : ℕ) (hd : d ≤ 4) (he : e ≤ 4)
    (hΓ : Γ.RightDerivedVanishingAbove d) (hG : G.RightDerivedVanishingAbove e) :
    (H 4).map (τ.canonicalTotalRightDerivedCoefficientMap.app (A⟦(2 : ℤ)⟧)) ≫
        (G.canonicalShiftedTruncationProjectionIso A 2 (-1) 4 (hG.mono he) 4 (by decide)).hom =
      (smallEtaleP264TailComparison_four.{u, w} X A d hd hΓ).hom ≫
        (H 4).map (τ.canonicalTotalRightDerivedCoefficientMap.app
          ((t.truncGE 0).obj (A⟦(2 : ℤ)⟧))) :=
  Functor.canonicalShiftedTruncationProjectionIso_coefficient_naturality τ
    A 2 (-1) 4 4 (hΓ.mono hd) (hG.mono he) 4 (by decide) (by decide)

end AlgebraicGeometry.Scheme.DerivedSections
