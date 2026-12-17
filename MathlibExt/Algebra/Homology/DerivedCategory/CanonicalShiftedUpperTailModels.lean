/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedUpperTruncationComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedCoefficientModel
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalComparison

/-!
# Actual models, units and maps of shifted upper tails

The input is the original shift followed by smart upper truncation. An existing
functorial K-injective resolution supplies its actual model and unit. The unit
quasi-isomorphism transports the upper cohomological bound to that same model,
without a lower bound on either the input or the model.

The existing canonical model comparison reads coefficient cohomology of the
model in the actual full derived upper-tail object. The original source map,
model map and coefficient unit retain their naturality squares. The coefficient
functor is additive and need not be exact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wG wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "qD" => HomotopyCategory.quotient D (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)
local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ LD
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Fh
local notation "H" => DerivedCategory.homologyFunctor D
local notation "Tco" => CochainComplex.shiftedUpperTruncationFunctor C
local notation "Tder" => CochainComplex.shiftedUpperDerivedTruncationFunctor (C := C)

/-- The actual coefficient-derived upper-tail functor on the full derived source. -/
def canonicalShiftedUpperTailFunctor (s b : ℤ) : DerivedCategory C ⥤ DerivedCategory D :=
  Tder s b ⋙ RF

/-- The actual map from the derived upper tail into the shifted original object. -/
def canonicalShiftedUpperTailInclusion (A : DerivedCategory C) (s b : ℤ) :
    (canonicalShiftedUpperTailFunctor F s b).obj A ⟶ RF.obj (A⟦s⟧) :=
  RF.map ((DerivedCategory.TStructure.t.truncLEι b).app (A⟦s⟧))

/-- The literal cochain input used by the actual supplied resolution factory. -/
abbrev shiftedUpperTailModel
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) : CochainComplex C ℤ :=
  κ.functor.obj ((Tco s b).obj A)

/-- The actual factory unit on the shift-then-truncation input. -/
abbrev shiftedUpperTailModelUnit
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) : (Tco s b).obj A ⟶
      shiftedUpperTailModel κ A s b :=
  κ.unit.app ((Tco s b).obj A)

/-- The original shifted, smart-truncated map is sent through the same supplied factory. -/
abbrev shiftedUpperTailModelMap
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    shiftedUpperTailModel κ A s b ⟶ shiftedUpperTailModel κ B s b :=
  κ.functor.map ((Tco s b).map f)

/-- Both original units commute with the actual model map. -/
@[reassoc]
theorem shiftedUpperTailModelUnit_naturality
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    shiftedUpperTailModelUnit κ A s b ≫ shiftedUpperTailModelMap κ f s b =
      (Tco s b).map f ≫ shiftedUpperTailModelUnit κ B s b :=
  (κ.unit.naturality ((Tco s b).map f)).symm

/-- The original tail inclusion is sent to the actual model of the shifted original input. -/
abbrev shiftedUpperTailModelInclusion
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) :
    shiftedUpperTailModel κ A s b ⟶ κ.functor.obj (A⟦s⟧) :=
  κ.functor.map ((A⟦s⟧).ιTruncLE b)

/-- The original tail inclusion and actual factory units give the literal model square. -/
@[reassoc]
theorem shiftedUpperTailModelInclusion_unit
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) :
    shiftedUpperTailModelUnit κ A s b ≫ shiftedUpperTailModelInclusion κ A s b =
      (A⟦s⟧).ιTruncLE b ≫ κ.unit.app (A⟦s⟧) :=
  (κ.unit.naturality ((A⟦s⟧).ιTruncLE b)).symm

/-- The actual unit and smart truncation earn the model's upper cohomological bound. -/
theorem shiftedUpperTailModel_isLE
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) : (shiftedUpperTailModel κ A s b).IsLE b := by
  let T := (Tco s b).obj A
  let u := shiftedUpperTailModelUnit κ A s b
  letI : T.IsLE b := by dsimp only [T, CochainComplex.shiftedUpperTruncationFunctor]; infer_instance
  letI : QuasiIso u := κ.quasiIso T
  rw [CochainComplex.isLE_iff]
  intro n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (T.isZero_of_isLE b n hn).of_iso (asIso (HomologicalComplex.homologyMap u n)).symm

/-- The native quotient and shift/truncation comparisons read the same actual input. -/
def shiftedUpperTailSourceChart (A : CochainComplex C ℤ) (s b : ℤ) :
    LC.obj (qC.obj ((Tco s b).obj A)) ≅ (Tder s b).obj (DerivedCategory.Q.obj A) :=
  (DerivedCategory.quotientCompQhIso C).app ((Tco s b).obj A) ≪≫
    CochainComplex.shiftedUpperTruncationDerivedIso A s b

/-- The source chart retains the actual shift-then-truncation map. -/
@[reassoc]
theorem shiftedUpperTailSourceChart_naturality
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    LC.map (qC.map ((Tco s b).map f)) ≫ (shiftedUpperTailSourceChart B s b).hom =
      (shiftedUpperTailSourceChart A s b).hom ≫ (Tder s b).map (DerivedCategory.Q.map f) := by
  dsimp only [shiftedUpperTailSourceChart, Iso.trans_hom]
  rw [← Category.assoc, (DerivedCategory.quotientCompQhIso C).hom.naturality,
    Category.assoc, CochainComplex.shiftedUpperTruncationDerivedIso_naturality,
    ← Category.assoc]

private theorem canonicalCoefficientComplexUnit_naturality
    {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    DerivedCategory.Q.map (Fc.map f) ≫ F.canonicalTotalRightDerivedComplexUnit B =
      F.canonicalTotalRightDerivedComplexUnit A ≫ RF.map (DerivedCategory.Q.map f) := by
  have hc := (DerivedCategory.quotientCompQhIso D).inv.naturality (Fc.map f)
  have hs := (DerivedCategory.quotientCompQhIso C).hom.naturality f
  have hη := ηF.naturality (qC.map f)
  dsimp only [canonicalTotalRightDerivedComplexUnit]
  rw [← Category.assoc, hc, Category.assoc, hη, Category.assoc,
    ← RF.map_comp, hs, RF.map_comp]
  simp only [Category.assoc]

/-- The actual complex-level coefficient unit, with the shift inside truncation on its target. -/
def canonicalShiftedUpperTailComplexUnit (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.obj (Fc.obj ((Tco s b).obj A)) ⟶
      (canonicalShiftedUpperTailFunctor F s b).obj (DerivedCategory.Q.obj A) :=
  F.canonicalTotalRightDerivedComplexUnit ((Tco s b).obj A) ≫
    RF.map (CochainComplex.shiftedUpperTruncationDerivedIso A s b).hom

/-- The complex-level unit retains the actual shifted, truncated coefficient map. -/
@[reassoc]
theorem canonicalShiftedUpperTailComplexUnit_naturality
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    DerivedCategory.Q.map (Fc.map ((Tco s b).map f)) ≫
        canonicalShiftedUpperTailComplexUnit F B s b =
      canonicalShiftedUpperTailComplexUnit F A s b ≫
        (canonicalShiftedUpperTailFunctor F s b).map (DerivedCategory.Q.map f) := by
  dsimp only [canonicalShiftedUpperTailComplexUnit]
  rw [← Category.assoc, canonicalCoefficientComplexUnit_naturality,
    Category.assoc, ← RF.map_comp,
    CochainComplex.shiftedUpperTruncationDerivedIso_naturality, RF.map_comp]
  simp only [Category.assoc]

/-- The full derived model computation uses the actual factory unit and native KI comparison. -/
def canonicalShiftedUpperTailDerivedModelIso
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.obj (Fc.obj (shiftedUpperTailModel κ A s b)) ≅
      (canonicalShiftedUpperTailFunctor F s b).obj (DerivedCategory.Q.obj A) := by
  let T := (Tco s b).obj A
  let u := shiftedUpperTailModelUnit κ A s b
  letI : QuasiIso u := κ.quasiIso T
  letI : (shiftedUpperTailModel κ A s b).IsKInjective := κ.kInjective T
  exact (DerivedCategory.quotientCompQhIso D).symm.app (Fc.obj (κ.functor.obj T)) ≪≫
    rightDerivedKInjectiveModelIso Fh LC RF ηF u ≪≫
      RF.mapIso (shiftedUpperTailSourceChart A s b)

/-- The actual coefficient map of the actual model unit is the same complex-level canonical unit. -/
@[reassoc]
theorem canonicalShiftedUpperTailDerivedModelIso_unit
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.map (Fc.map (shiftedUpperTailModelUnit κ A s b)) ≫
        (canonicalShiftedUpperTailDerivedModelIso F κ A s b).hom =
      canonicalShiftedUpperTailComplexUnit F A s b := by
  let T := (Tco s b).obj A
  let u := shiftedUpperTailModelUnit κ A s b
  letI : QuasiIso u := κ.quasiIso T
  letI : (shiftedUpperTailModel κ A s b).IsKInjective := κ.kInjective T
  have hc := (DerivedCategory.quotientCompQhIso D).inv.naturality (Fc.map u)
  dsimp only [canonicalShiftedUpperTailDerivedModelIso, canonicalShiftedUpperTailComplexUnit,
    canonicalTotalRightDerivedComplexUnit, shiftedUpperTailSourceChart, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, hc, Category.assoc,
    rightDerivedKInjectiveModelIso_unit, RF.map_comp]
  simp only [Category.assoc]

/-- The full derived computation retains the actual mapped factory lift of the original input map. -/
@[reassoc]
theorem canonicalShiftedUpperTailDerivedModelIso_naturality
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    DerivedCategory.Q.map (Fc.map (shiftedUpperTailModelMap κ f s b)) ≫
        (canonicalShiftedUpperTailDerivedModelIso F κ B s b).hom =
      (canonicalShiftedUpperTailDerivedModelIso F κ A s b).hom ≫
        (canonicalShiftedUpperTailFunctor F s b).map (DerivedCategory.Q.map f) := by
  let T := (Tco s b).obj A
  let T' := (Tco s b).obj B
  let g := (Tco s b).map f
  letI : QuasiIso (κ.unit.app T) := κ.quasiIso T
  letI : QuasiIso (κ.unit.app T') := κ.quasiIso T'
  letI : (κ.functor.obj T).IsKInjective := κ.kInjective T
  letI : (κ.functor.obj T').IsKInjective := κ.kInjective T'
  have hc := (DerivedCategory.quotientCompQhIso D).inv.naturality (Fc.map (κ.functor.map g))
  dsimp only [canonicalShiftedUpperTailDerivedModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, hc, Category.assoc,
    rightDerivedKInjectiveModelIso_naturality Fh LC RF ηF g (κ.functor.map g)
      (κ.unit.app T) (κ.unit.app T') (κ.unit.naturality g).symm,
    Category.assoc, ← RF.map_comp, shiftedUpperTailSourceChart_naturality, RF.map_comp]
  simp only [Category.assoc]

/-- The canonical cohomology unit on the actual input, read in the literal full-derived tail. -/
def canonicalShiftedUpperTailCohomologyUnit (A : CochainComplex C ℤ) (s b n : ℤ) :
    (Fc.obj ((Tco s b).obj A)).homology n ⟶
      (H n).obj ((canonicalShiftedUpperTailFunctor F s b).obj (DerivedCategory.Q.obj A)) :=
  F.canonicalDerivedCoefficientCohomologyUnit ((Tco s b).obj A) n ≫
    (H n).map (RF.map (shiftedUpperTailSourceChart A s b).hom)

/-- The existing canonical comparison is computed from the actual factory unit,
not supplied as a desired result isomorphism. -/
def canonicalShiftedUpperTailModelCohomologyIso
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    (Fc.obj (shiftedUpperTailModel κ A s b)).homology n ≅
      (H n).obj ((canonicalShiftedUpperTailFunctor F s b).obj (DerivedCategory.Q.obj A)) := by
  let T := (Tco s b).obj A
  letI : QuasiIso (shiftedUpperTailModelUnit κ A s b) := κ.quasiIso T
  letI : (shiftedUpperTailModel κ A s b).IsKInjective := κ.kInjective T
  exact F.canonicalRightDerivedCoefficientModelCohomologyIso
    (shiftedUpperTailModelUnit κ A s b) n ≪≫
      (H n).mapIso (RF.mapIso (shiftedUpperTailSourceChart A s b))

/-- The actual coefficient image of the actual factory unit gives the original
canonical cohomology unit on the literal derived upper tail. -/
@[reassoc]
theorem canonicalShiftedUpperTailModelCohomologyIso_unit
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map (shiftedUpperTailModelUnit κ A s b)) n ≫
        (canonicalShiftedUpperTailModelCohomologyIso F κ A s b n).hom =
      canonicalShiftedUpperTailCohomologyUnit F A s b n := by
  let T := (Tco s b).obj A
  letI : QuasiIso (shiftedUpperTailModelUnit κ A s b) := κ.quasiIso T
  letI : (shiftedUpperTailModel κ A s b).IsKInjective := κ.kInjective T
  dsimp only [canonicalShiftedUpperTailModelCohomologyIso,
    canonicalShiftedUpperTailCohomologyUnit, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, canonicalRightDerivedCoefficientModelCohomologyIso_unit]

/-- The actual model map reads the actual canonical derived map of the literal tail. -/
@[reassoc]
theorem canonicalShiftedUpperTailModelCohomologyIso_naturality
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map (shiftedUpperTailModelMap κ f s b)) n ≫
        (canonicalShiftedUpperTailModelCohomologyIso F κ B s b n).hom =
      (canonicalShiftedUpperTailModelCohomologyIso F κ A s b n).hom ≫
        (H n).map ((canonicalShiftedUpperTailFunctor F s b).map (DerivedCategory.Q.map f)) := by
  let T := (Tco s b).obj A
  let T' := (Tco s b).obj B
  let g := (Tco s b).map f
  letI : QuasiIso (shiftedUpperTailModelUnit κ A s b) := κ.quasiIso T
  letI : QuasiIso (shiftedUpperTailModelUnit κ B s b) := κ.quasiIso T'
  letI : (shiftedUpperTailModel κ A s b).IsKInjective := κ.kInjective T
  letI : (shiftedUpperTailModel κ B s b).IsKInjective := κ.kInjective T'
  dsimp only [canonicalShiftedUpperTailModelCohomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, canonicalRightDerivedCoefficientModelCohomologyIso_naturality
    F g (κ.functor.map g) (κ.unit.app T) (κ.unit.app T') (κ.unit.naturality g).symm n,
    Category.assoc, ← (H n).map_comp, ← RF.map_comp,
    shiftedUpperTailSourceChart_naturality, RF.map_comp, (H n).map_comp]
  simp only [Category.assoc]

/-- Naturality of the literal termwise coefficient unit uses the original model-unit square. -/
@[reassoc]
theorem canonicalShiftedUpperTailCohomologyUnit_naturality
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map ((Tco s b).map f)) n ≫
        canonicalShiftedUpperTailCohomologyUnit F B s b n =
      canonicalShiftedUpperTailCohomologyUnit F A s b n ≫
        (H n).map ((canonicalShiftedUpperTailFunctor F s b).map (DerivedCategory.Q.map f)) := by
  rw [← canonicalShiftedUpperTailModelCohomologyIso_unit F κ B s b n,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← Fc.map_comp,
    ← shiftedUpperTailModelUnit_naturality, Fc.map_comp, HomologicalComplex.homologyMap_comp,
    Category.assoc, canonicalShiftedUpperTailModelCohomologyIso_naturality,
    ← Category.assoc, canonicalShiftedUpperTailModelCohomologyIso_unit]

/-- The actual native quotient and shift comparison of the shifted original input. -/
def shiftedCochainSourceChart (A : CochainComplex C ℤ) (s : ℤ) :
    LC.obj (qC.obj (A⟦s⟧)) ≅ (DerivedCategory.Q.obj A)⟦s⟧ :=
  (DerivedCategory.quotientCompQhIso C).app (A⟦s⟧) ≪≫
    (DerivedCategory.Q.commShiftIso s).app A

/-- The input chart retains the literal tail inclusion and the literal derived inclusion. -/
@[reassoc]
theorem shiftedUpperTailSourceChart_inclusion (A : CochainComplex C ℤ) (s b : ℤ) :
    LC.map (qC.map ((A⟦s⟧).ιTruncLE b)) ≫ (shiftedCochainSourceChart A s).hom =
      (shiftedUpperTailSourceChart A s b).hom ≫
        (DerivedCategory.TStructure.t.truncLEι b).app ((DerivedCategory.Q.obj A)⟦s⟧) := by
  dsimp only [shiftedCochainSourceChart, shiftedUpperTailSourceChart, Iso.trans_hom]
  rw [← Category.assoc, (DerivedCategory.quotientCompQhIso C).hom.naturality,
    Category.assoc, ← CochainComplex.shiftedUpperTruncationDerivedIso_inclusion]
  simp only [Category.assoc]

/-- The existing actual model computes coefficients on the shifted original input. -/
def canonicalShiftedCochainModelCohomologyIso
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s n : ℤ) :
    (Fc.obj (κ.functor.obj (A⟦s⟧))).homology n ≅
      (H n).obj (RF.obj ((DerivedCategory.Q.obj A)⟦s⟧)) := by
  letI : QuasiIso (κ.unit.app (A⟦s⟧)) := κ.quasiIso (A⟦s⟧)
  letI : (κ.functor.obj (A⟦s⟧)).IsKInjective := κ.kInjective (A⟦s⟧)
  exact F.canonicalRightDerivedCoefficientModelCohomologyIso (κ.unit.app (A⟦s⟧)) n ≪≫
    (H n).mapIso (RF.mapIso (shiftedCochainSourceChart A s))

/-- The literal canonical coefficient unit on the shifted original input. -/
def canonicalShiftedCochainCohomologyUnit (A : CochainComplex C ℤ) (s n : ℤ) :
    (Fc.obj (A⟦s⟧)).homology n ⟶ (H n).obj (RF.obj ((DerivedCategory.Q.obj A)⟦s⟧)) :=
  F.canonicalDerivedCoefficientCohomologyUnit (A⟦s⟧) n ≫
    (H n).map (RF.map (shiftedCochainSourceChart A s).hom)

/-- The actual shifted-model unit retains the literal shifted canonical unit. -/
@[reassoc]
theorem canonicalShiftedCochainModelCohomologyIso_unit
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map (κ.unit.app (A⟦s⟧))) n ≫
        (canonicalShiftedCochainModelCohomologyIso F κ A s n).hom =
      canonicalShiftedCochainCohomologyUnit F A s n := by
  letI : QuasiIso (κ.unit.app (A⟦s⟧)) := κ.quasiIso (A⟦s⟧)
  letI : (κ.functor.obj (A⟦s⟧)).IsKInjective := κ.kInjective (A⟦s⟧)
  dsimp only [canonicalShiftedCochainModelCohomologyIso,
    canonicalShiftedCochainCohomologyUnit, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, canonicalRightDerivedCoefficientModelCohomologyIso_unit]

/-- The actual model of the tail inclusion reads the literal derived inclusion. -/
@[reassoc]
theorem canonicalShiftedUpperTailModelInclusion_cohomology
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map (shiftedUpperTailModelInclusion κ A s b)) n ≫
        (canonicalShiftedCochainModelCohomologyIso F κ A s n).hom =
      (canonicalShiftedUpperTailModelCohomologyIso F κ A s b n).hom ≫
        (H n).map (canonicalShiftedUpperTailInclusion F (DerivedCategory.Q.obj A) s b) := by
  let T := (Tco s b).obj A
  let U := A⟦s⟧
  let i := U.ιTruncLE b
  letI : QuasiIso (κ.unit.app T) := κ.quasiIso T
  letI : QuasiIso (κ.unit.app U) := κ.quasiIso U
  letI : (κ.functor.obj T).IsKInjective := κ.kInjective T
  letI : (κ.functor.obj U).IsKInjective := κ.kInjective U
  dsimp only [canonicalShiftedCochainModelCohomologyIso,
    canonicalShiftedUpperTailModelCohomologyIso, canonicalShiftedUpperTailInclusion,
    Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, canonicalRightDerivedCoefficientModelCohomologyIso_naturality
    F i (κ.functor.map i) (κ.unit.app T) (κ.unit.app U) (κ.unit.naturality i).symm n,
    Category.assoc, ← (H n).map_comp, ← RF.map_comp,
    shiftedUpperTailSourceChart_inclusion, RF.map_comp, (H n).map_comp]
  simp only [Category.assoc]

/-- The actual tail inclusion preserves the canonical coefficient units on both inputs. -/
@[reassoc]
theorem canonicalShiftedUpperTailCohomologyUnit_inclusion
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map ((A⟦s⟧).ιTruncLE b)) n ≫
        canonicalShiftedCochainCohomologyUnit F A s n =
      canonicalShiftedUpperTailCohomologyUnit F A s b n ≫
        (H n).map (canonicalShiftedUpperTailInclusion F (DerivedCategory.Q.obj A) s b) := by
  rw [← canonicalShiftedCochainModelCohomologyIso_unit F κ A s n,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← Fc.map_comp,
    ← shiftedUpperTailModelInclusion_unit, Fc.map_comp, HomologicalComplex.homologyMap_comp,
    Category.assoc, canonicalShiftedUpperTailModelInclusion_cohomology,
    ← Category.assoc, canonicalShiftedUpperTailModelCohomologyIso_unit]

/-- The actual inclusion into the shifted original derived object is natural. -/
@[reassoc]
theorem canonicalShiftedUpperTailInclusion_naturality
    {A B : DerivedCategory C} (f : A ⟶ B) (s b : ℤ) :
    (canonicalShiftedUpperTailFunctor F s b).map f ≫
        canonicalShiftedUpperTailInclusion F B s b =
      canonicalShiftedUpperTailInclusion F A s b ≫
        RF.map ((shiftFunctor (DerivedCategory C) s).map f) := by
  dsimp only [canonicalShiftedUpperTailInclusion, canonicalShiftedUpperTailFunctor,
    CochainComplex.shiftedUpperDerivedTruncationFunctor, Functor.comp_map]
  rw [← RF.map_comp, ← RF.map_comp, (DerivedCategory.TStructure.t.truncLEι b).naturality]

end CategoryTheory.Functor
