/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitudeGrothendieck
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-!
# Upper amplitude of total sections on the full small étale site

For abelian groups in the scheme's universe, the affine étale basis earns
the Grothendieck structure of sheaves on the full small étale site. We use
that source-category structure directly. No essentially small presentation
of the full site in this universe is an assumption.

The functor below is the existing native homotopy total right derived
functor of Γ. Its original unit, transported through the cochain quotient,
agrees with the native cochain unit followed by the established comparison.
It computes on K-injective complexes. An explicit uniform upper bound on
ordinary right-derived Γ then gives upper amplitude on every derived object,
including those unbounded below. The bound is not proved for the scheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u wS wA

namespace AlgebraicGeometry.Scheme.SmallEtaleUpperAmplitude

/-- **The original full-site sheaf category in the scheme universe.**
For $X:\mathrm{Scheme}_u$, the coefficient category is exactly
$\mathrm{Sheaf}(X.\mathrm{smallEtaleTopology},\mathrm{AddCommGrpCat}_u)$.

Source: derived here. -/
abbrev coefficientCategory (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

/-- **The original full-site global-sections functor.**
For the same $X$, use the existing $\Gamma$ from its full small étale sheaf category
in universe $u$ to $\mathrm{AddCommGrpCat}_u$.

Source: derived here. -/
abbrev sectionsFunctor (X : Scheme.{u}) : coefficientCategory X ⥤ AddCommGrpCat.{u} :=
  Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}

variable (X : Scheme.{u})
  [HasDerivedCategory.{wS} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  [HasDerivedCategory.{wA} AddCommGrpCat.{u}]

local notation "Sh" => coefficientCategory X
local notation "Γ" => sectionsFunctor X

local instance : Γ.Additive :=
  (CategoryTheory.constantSheafΓAdj X.smallEtaleTopology
    AddCommGrpCat.{u}).right_adjoint_additive

/-- **The original homotopy total right-derived global-sections functor.**
For the same $X$ and the given derived-category universes, this is precisely the
existing total right-derived functor of $\Gamma$ through the homotopy quotient.

Source: derived here. -/
abbrev totalSectionsFunctor : DerivedCategory Sh ⥤ DerivedCategory AddCommGrpCat.{u} :=
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso Sh (.up ℤ))

/-- **The original homotopy total-derived global-sections unit.**
For the same $X$ and derived-category universes, retain the actual native unit from
$\Gamma$ on homotopy complexes to the displayed total right-derived functor.

Source: derived here. -/
abbrev totalSectionsUnit :
    (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      DerivedCategory.Qh ⋙ totalSectionsFunctor X :=
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
    DerivedCategory.Qh (HomotopyCategory.quasiIso Sh (.up ℤ))

local notation "RΓ" => totalSectionsFunctor X
local notation "α" => totalSectionsUnit X

/-- The native cochain unit and the original homotopy total-derived unit
agree at each original complex after the canonical comparison. -/
theorem cochainUnit_comp_homotopyIso (K : CochainComplex Sh ℤ) :
    Γ.rightDerivedFunctorCochainUnit.app K ≫
        Γ.rightDerivedFunctorCochainHomotopyIso.hom.app (DerivedCategory.Q.obj K) =
      (Γ.cochainUnitOfHomotopy RΓ α).app K := by
  simpa only [NatTrans.comp_app, whiskerLeft] using
    NatTrans.congr_app Γ.rightDerivedFunctorCochainHomotopyIso_unit K

/-- The computing unit retains the four original cochain-localization factors. -/
theorem cochainUnitOfHomotopy_app (K : CochainComplex Sh ℤ) :
    (Γ.cochainUnitOfHomotopy RΓ α).app K =
      (DerivedCategory.quotientCompQhIso AddCommGrpCat.{u}).inv.app
          ((Γ.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((Γ.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
        α.app ((HomotopyCategory.quotient Sh (.up ℤ)).obj K) ≫
        RΓ.map ((DerivedCategory.quotientCompQhIso Sh).hom.app K) :=
  Γ.cochainUnitOfHomotopy_app RΓ α K

/-- On a K-injective complex, this original computing unit is invertible. -/
theorem isIso_cochainUnitOfHomotopy_of_isKInjective
    (I : CochainComplex Sh ℤ) [I.IsKInjective] :
    IsIso ((Γ.cochainUnitOfHomotopy RΓ α).app I) :=
  Γ.isIso_cochainUnitOfHomotopy_totalRightDerived_of_isKInjective I

/-- An explicit ordinary Γ bound gives upper amplitude for the same native
total derived sections of any unbounded object on the full small étale site. -/
theorem totalRightDerived_isLE_of_vanishesAbove
    (d : ℕ) (hΓ : FunctorFamily.VanishesAbove Γ.rightDerived d)
    (K : DerivedCategory Sh) (b : ℤ) (hK : K.IsLE b) :
    (RΓ.obj K).IsLE (b + (d : ℤ)) :=
  Γ.isLE_totalRightDerived_homotopy_of_isGrothendieckAbelian d hΓ K b hK

/-- The generic canonical3/4 consequence specializes to actual total Γ
on the full small étale site, with its ordinary coefficient bound explicit. -/
theorem totalRightDerived_three_four_truncLE_shift_two
    (d : ℕ) (hΓ : FunctorFamily.VanishesAbove Γ.rightDerived d)
    (K : DerivedCategory Sh) (hd : d ≤ 3) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 3).obj
      (RΓ.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧)))) ∧
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 4).obj
      (RΓ.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧)))) :=
  Γ.isZero_homology_three_and_four_totalRightDerived_truncLE_shift_two d hΓ K hd

/-- With ordinary coefficient bound at most4, the same actual full-site
Γ has zero H⁴ on τ≤−1(K[2]) for any unbounded derived K. -/
theorem totalRightDerived_four_truncLE_shift_two
    (d : ℕ) (hΓ : FunctorFamily.VanishesAbove Γ.rightDerived d)
    (K : DerivedCategory Sh) (hd : d ≤ 4) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 4).obj
      (RΓ.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧)))) :=
  Γ.isZero_homology_four_totalRightDerived_truncLE_shift_two d hΓ K hd

end AlgebraicGeometry.Scheme.SmallEtaleUpperAmplitude
