/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteGammaModelBound
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedCoefficientModel

/-!
# Finite global-sections dimension on canonical unbounded derived cohomology

The actual unit of the supplied K-injective factory compares the shifted,
smart-truncated complex with its termwise injective model. The existing
canonical right-derived unit identifies model cohomology with derived global
sections. The finite-dimension bound therefore holds for that same derived
value. The literal global-sections unit and shifted, truncated maps retain
their cohomology equations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w p q

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Sh" => Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}
local notation "Q" => HomotopyCategory.quotient Sh (ComplexShape.up ℤ)

variable [HasDerivedCategory.{p} Sh] [HasDerivedCategory.{q} AddCommGrpCat.{max u w}]

local notation "L" => (DerivedCategory.Qh :
  HomotopyCategory Sh (ComplexShape.up ℤ) ⥤ DerivedCategory Sh)
local notation "QhAb" => (DerivedCategory.Qh :
  HomotopyCategory AddCommGrpCat.{max u w} (ComplexShape.up ℤ) ⥤
    DerivedCategory AddCommGrpCat.{max u w})
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ QhAb)
local notation "H" => DerivedCategory.homologyFunctor AddCommGrpCat.{max u w}

/-- Uniform finite dimension bounds canonical derived sections of the same
shifted, smart-truncated input in every integer degree above the strict bound. -/
theorem smallEtaleShiftTruncLE_derivedSections_homology_above
    (κ : CochainComplex.FunctorialKInjectiveResolution Sh)
    (K : CochainComplex Sh ℤ) (s b : ℤ) (d : ℕ)
    (hΓ : Γ.RightDerivedVanishingAbove d) (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsZero ((H n).obj
      (RΓ.obj (L.obj (Q.obj (smallEtaleShiftTruncLE.{u, w} X K s b))))) := by
  let T := smallEtaleShiftTruncLE.{u, w} X K s b
  let I := smallEtaleShiftTruncLEModel.{u, w} X κ K s b
  let η := smallEtaleShiftTruncLEUnit.{u, w} X κ K s b
  haveI : QuasiIso η := κ.quasiIso T
  haveI : I.IsKInjective := κ.kInjective T
  haveI : ∀ q : ℤ, Injective (I.X q) := fun q ↦ κ.injective T q
  have hI : ∀ q : ℤ, b < q → IsZero (I.homology q) :=
    fun q hq ↦ smallEtaleShiftTruncLEModel_homology_above.{u, w} X κ K s b q hq
  have hmodel := Functor.isZero_homology_map_of_rightDerivedVanishingAbove
    Γ I b d hI hΓ n hn
  let e := Functor.canonicalRightDerivedCoefficientModelCohomologyIso Γ η n
  exact hmodel.of_iso e.symm

/-- Dimension at most three gives both H3 and H4 of the canonical derived value. -/
theorem smallEtaleShiftTruncLE_derivedSections_three_four
    (κ : CochainComplex.FunctorialKInjectiveResolution Sh)
    (K : CochainComplex Sh ℤ) (s : ℤ) (d : ℕ) (hd : d ≤ 3)
    (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((H 3).obj
      (RΓ.obj (L.obj (Q.obj (smallEtaleShiftTruncLE.{u, w} X K s (-1)))))) ∧
    IsZero ((H 4).obj
      (RΓ.obj (L.obj (Q.obj (smallEtaleShiftTruncLE.{u, w} X K s (-1)))))) := by
  exact ⟨smallEtaleShiftTruncLE_derivedSections_homology_above X κ K s (-1) 3
      (hΓ.mono hd) 3 (by decide),
    smallEtaleShiftTruncLE_derivedSections_homology_above X κ K s (-1) 3
      (hΓ.mono hd) 4 (by decide)⟩

/-- Dimension at most four gives H4 at the strict boundary. -/
theorem smallEtaleShiftTruncLE_derivedSections_four
    (κ : CochainComplex.FunctorialKInjectiveResolution Sh)
    (K : CochainComplex Sh ℤ) (s : ℤ) (d : ℕ) (hd : d ≤ 4)
    (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((H 4).obj
      (RΓ.obj (L.obj (Q.obj (smallEtaleShiftTruncLE.{u, w} X K s (-1)))))) := by
  exact smallEtaleShiftTruncLE_derivedSections_homology_above X κ K s (-1) 4
    (hΓ.mono hd) 4 (by decide)

/-- Global sections of the literal supplied factory unit followed by model
agreement is the public canonical right-derived unit on cohomology. -/
@[reassoc]
theorem smallEtaleShiftTruncLE_sectionsUnit_canonical_cohomology
    (κ : CochainComplex.FunctorialKInjectiveResolution Sh)
    (K : CochainComplex Sh ℤ) (s b n : ℤ) :
    let T := smallEtaleShiftTruncLE.{u, w} X K s b
    let η := smallEtaleShiftTruncLEUnit.{u, w} X κ K s b
    letI : QuasiIso η := κ.quasiIso T
    letI : (smallEtaleShiftTruncLEModel.{u, w} X κ K s b).IsKInjective := κ.kInjective T
    HomologicalComplex.homologyMap (smallEtaleShiftTruncLESectionsUnit.{u, w} X κ K s b) n ≫
        (Functor.canonicalRightDerivedCoefficientModelCohomologyIso Γ η n).hom =
      Functor.canonicalDerivedCoefficientCohomologyUnit Γ T n := by
  let T := smallEtaleShiftTruncLE.{u, w} X K s b
  let η := smallEtaleShiftTruncLEUnit.{u, w} X κ K s b
  haveI : QuasiIso η := κ.quasiIso T
  haveI : (smallEtaleShiftTruncLEModel.{u, w} X κ K s b).IsKInjective := κ.kInjective T
  exact Functor.canonicalRightDerivedCoefficientModelCohomologyIso_unit Γ η n

/-- The actual shifted, truncated map and its supplied factory lift commute
with canonical derived cohomology through the same model comparisons. -/
@[reassoc]
theorem smallEtaleShiftTruncLE_modelMap_canonical_cohomology
    (κ : CochainComplex.FunctorialKInjectiveResolution Sh)
    {K K' : CochainComplex Sh ℤ} (f : K ⟶ K') (s b n : ℤ) :
    let T := smallEtaleShiftTruncLE.{u, w} X K s b
    let T' := smallEtaleShiftTruncLE.{u, w} X K' s b
    let g := CochainComplex.truncLEMap
      ((shiftFunctor (CochainComplex Sh ℤ) s).map f) b
    let η := smallEtaleShiftTruncLEUnit.{u, w} X κ K s b
    let η' := smallEtaleShiftTruncLEUnit.{u, w} X κ K' s b
    letI : QuasiIso η := κ.quasiIso T
    letI : QuasiIso η' := κ.quasiIso T'
    letI : (κ.functor.obj T).IsKInjective := κ.kInjective T
    letI : (κ.functor.obj T').IsKInjective := κ.kInjective T'
    HomologicalComplex.homologyMap
        ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map (κ.functor.map g)) n ≫
        (Functor.canonicalRightDerivedCoefficientModelCohomologyIso Γ η' n).hom =
      (Functor.canonicalRightDerivedCoefficientModelCohomologyIso Γ η n).hom ≫
        (H n).map (RΓ.map (L.map (Q.map g))) := by
  let T := smallEtaleShiftTruncLE.{u, w} X K s b
  let T' := smallEtaleShiftTruncLE.{u, w} X K' s b
  let g := CochainComplex.truncLEMap
    ((shiftFunctor (CochainComplex Sh ℤ) s).map f) b
  let η := smallEtaleShiftTruncLEUnit.{u, w} X κ K s b
  let η' := smallEtaleShiftTruncLEUnit.{u, w} X κ K' s b
  haveI : QuasiIso η := κ.quasiIso T
  haveI : QuasiIso η' := κ.quasiIso T'
  haveI : (κ.functor.obj T).IsKInjective := κ.kInjective T
  haveI : (κ.functor.obj T').IsKInjective := κ.kInjective T'
  exact Functor.canonicalRightDerivedCoefficientModelCohomologyIso_naturality Γ
    g (κ.functor.map g) η η' (κ.unit.naturality g).symm n

end AlgebraicGeometry.Scheme.DerivedSections
