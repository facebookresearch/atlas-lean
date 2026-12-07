/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ScalarTowerDiagrams

/-!
# Direct and successive scalar-extension Hopf coherence

Actual balanced cancellation identifies every original graded tensor
and unit leg. The earned native homology comparison then proves
coherence of multiplication, coproduct, unit, counit, antipode and
both convolution paths. These are equalities of actual T-linear
diagrams, not supplied output Hopf laws.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v w x

namespace HomologicalComplex.HomologyBialgebra.ProjectiveFlat.TowerDiagrams

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]
local notation "MR" => ModuleCat.{max u v w x} R
local notation "E" => ModuleCat.extendScalars

local instance : HasFiniteBiproducts MR := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MR :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, max v w x} (R := R)

variable (f : R →+* S) (g : S →+* T)
  (A : HopfEligible.{u, max v w x} R) (n : ℕ)

/-- The actual direct and successive multiplication diagrams agree. -/
@[reassoc]
theorem mul_direct :
    ScalarDiagrams.mul (g.comp f) A n ≫ directComparison f g A n =
      (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app
          (((ScalarDiagrams.sourceHomology A).X ⊗ (ScalarDiagrams.sourceHomology A).X) n) ≫
        mul f g A n := by
  apply (cancel_mono (comparison f g A n).hom).mp
  rw [Category.assoc, comparison_direct]
  simp only [ScalarDiagrams.mul, mul, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact ModuleCat.ScalarBaseChange.extensionCompIso_hom_naturality f g
    (MonObj.mul (X := (ScalarDiagrams.sourceHomology A).X) n)

/-- The actual direct and successive unit diagrams agree through the original unit scalar view. -/
@[reassoc]
theorem one_direct :
    ScalarDiagrams.one (g.comp f) A n ≫ directComparison f g A n =
      (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app
          ((𝟙_ (GradedObject ℕ MR)) n) ≫ one f g A n := by
  apply (cancel_mono (comparison f g A n).hom).mp
  rw [Category.assoc, comparison_direct]
  simp only [ScalarDiagrams.one, one, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact ModuleCat.ScalarBaseChange.extensionCompIso_hom_naturality f g
    (MonObj.one (X := (ScalarDiagrams.sourceHomology A).X) n)

/-- The actual direct and successive coproduct diagrams agree through balanced tensor cancellation. -/
@[reassoc]
theorem comul_direct :
    directComparison f g A n ≫ comul f g A n =
      ScalarDiagrams.comul (g.comp f) A n ≫
        (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app
          (((ScalarDiagrams.sourceHomology A).X ⊗ (ScalarDiagrams.sourceHomology A).X) n) := by
  rw [comul, ← Category.assoc, comparison_direct, Category.assoc,
    ← ModuleCat.ScalarBaseChange.extensionCompIso_hom_naturality]
  rfl

/-- The actual direct and successive counit diagrams agree through the original unit scalar view. -/
@[reassoc]
theorem counit_direct :
    directComparison f g A n ≫ counit f g A n =
      ScalarDiagrams.counit (g.comp f) A n ≫
        (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app
          ((𝟙_ (GradedObject ℕ MR)) n) := by
  rw [counit, ← Category.assoc, comparison_direct, Category.assoc,
    ← ModuleCat.ScalarBaseChange.extensionCompIso_hom_naturality]
  rfl

/-- The actual direct and successive native homology antipodes commute with the complex scalar view. -/
@[reassoc]
theorem antipode_direct :
    ScalarDiagrams.antipode (g.comp f) A n ≫ directComparison f g A n =
      directComparison f g A n ≫ antipode f g A n := by
  have h := ScalarBaseChange.scalarHomologyMap_tower f g A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 n
    (HopfObj.antipode (X := (ScalarDiagrams.sourceHomology A).X) n)
  simpa only [ScalarBaseChange.scalarHomologyMap, ScalarBaseChange.successiveHomologyMap,
    ScalarBaseChange.successiveHomologyComparisonIso, ScalarDiagrams.antipode_eq,
    antipode_eq] using h

/-- The actual left convolution paths agree under direct-to-successive scalar cancellation. -/
@[reassoc]
theorem leftConvolution_direct :
    ScalarDiagrams.leftConvolution (g.comp f) A n ≫ directComparison f g A n =
      directComparison f g A n ≫ leftConvolution f g A n := by
  exact ScalarBaseChange.scalarHomologyMap_tower f g A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 n
    ((ComonObj.comul (X := (ScalarDiagrams.sourceHomology A).X) ≫
      HopfObj.antipode (X := (ScalarDiagrams.sourceHomology A).X) ▷
        (ScalarDiagrams.sourceHomology A).X ≫
      MonObj.mul (X := (ScalarDiagrams.sourceHomology A).X)) n)

/-- The actual right convolution paths agree through the same balanced scalar view. -/
@[reassoc]
theorem rightConvolution_direct :
    ScalarDiagrams.rightConvolution (g.comp f) A n ≫ directComparison f g A n =
      directComparison f g A n ≫ rightConvolution f g A n := by
  exact ScalarBaseChange.scalarHomologyMap_tower f g A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 n
    ((ComonObj.comul (X := (ScalarDiagrams.sourceHomology A).X) ≫
      (ScalarDiagrams.sourceHomology A).X ◁
        HopfObj.antipode (X := (ScalarDiagrams.sourceHomology A).X) ≫
      MonObj.mul (X := (ScalarDiagrams.sourceHomology A).X)) n)

/-- The actual counit-unit projections also agree through direct-to-successive scalar cancellation. -/
@[reassoc]
theorem unitCounit_direct :
    ScalarDiagrams.unitCounit (g.comp f) A n ≫ directComparison f g A n =
      directComparison f g A n ≫ unitCounit f g A n := by
  rw [← ScalarDiagrams.leftConvolution_eq_unitCounit,
    ← leftConvolution_eq_unitCounit]
  exact leftConvolution_direct f g A n

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat.TowerDiagrams
