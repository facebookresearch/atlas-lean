/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeBoundedLeftExactVertical
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalUnderModelCohomology
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# The actual canonical derived vertical truncation map

The existing canonical total right-derived functor is computed by the
actual native bounded injective model and its quasi-isomorphic unit. The
comparison is the native localization/derived-unit comparison, not an
isomorphism supplied by the caller.

Apply this actual functor to `K → τ≥n K`. Its target is computed in the
first retained degree by the genuine left-exact kernel comparison. This
defines `H^n(RF K) → F(H^n K)` and proves equality with the original model
homology comparison after the actual derived comparison. Naturality,
lower-bound independence and single-object normalization concern those
literal maps. No spectral sequence is imported here.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

universe uC vC wC wG uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

local notation "qC" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (ComplexShape.up ℤ) ⥤ DerivedCategory D)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ LD)
local notation "H" => DerivedCategory.homologyFunctor D
local notation "Fc" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The existing actual bounded-model comparison, read at the literal native derived object `Q K`. -/
def canonicalBoundedCoefficientHomologyIso
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (Fc.obj (CochainComplex.nativeBoundedInjectiveModel K b)).homology n ≅
      (H n).obj (RF.obj (DerivedCategory.Q.obj K)) :=
  canonicalRightDerivedCoefficientModelCohomologyIso F
      (CochainComplex.nativeBoundedInjectiveModelUnit K b) n ≪≫
    (H n).mapIso (RF.mapIso ((DerivedCategory.quotientCompQhIso C).app K))

/-- The actual canonical cohomology unit, including the native quotient-to-derived identification. -/
def canonicalCochainCohomologyUnit (K : CochainComplex C ℤ) (n : ℤ) :
    (Fc.obj K).homology n ⟶ (H n).obj (RF.obj (DerivedCategory.Q.obj K)) :=
  canonicalDerivedCoefficientCohomologyUnit F K n ≫
    (H n).map (RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K))

theorem canonicalBoundedCoefficientHomologyIso_unit
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    homologyMap (Fc.map (CochainComplex.nativeBoundedInjectiveModelUnit K b)) n ≫
        (canonicalBoundedCoefficientHomologyIso F K b n).hom =
      canonicalCochainCohomologyUnit F K n := by
  rw [canonicalBoundedCoefficientHomologyIso, Iso.trans_hom, ← Category.assoc,
    canonicalRightDerivedCoefficientModelCohomologyIso_unit]
  rfl

/-- The native bounded model map reads the actual derived image of the original complex map. -/
theorem canonicalBoundedCoefficientHomologyIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    homologyMap (Fc.map (CochainComplex.nativeBoundedInjectiveModelMap f b c)) n ≫
        (canonicalBoundedCoefficientHomologyIso F L c n).hom =
      (canonicalBoundedCoefficientHomologyIso F K b n).hom ≫
        (H n).map (RF.map (DerivedCategory.Q.map f)) := by
  have hmodel := canonicalRightDerivedCoefficientModelCohomologyIso_naturality_of_homotopy F f
    (CochainComplex.nativeBoundedInjectiveModelMap f b c)
    (CochainComplex.nativeBoundedInjectiveModelUnit K b)
    (CochainComplex.nativeBoundedInjectiveModelUnit L c)
    (CochainComplex.nativeBoundedInjectiveModelMap_unitHomotopy f b c) n
  have hQ := (DerivedCategory.quotientCompQhIso C).hom.naturality f
  have hQH : (H n).map (RF.map (LC.map (qC.map f))) ≫
        (H n).map (RF.map ((DerivedCategory.quotientCompQhIso C).hom.app L)) =
      (H n).map (RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K)) ≫
        (H n).map (RF.map (DerivedCategory.Q.map f)) := by
    rw [← (H n).map_comp, ← RF.map_comp, ← (H n).map_comp, ← RF.map_comp, hQ]
  simp only [canonicalBoundedCoefficientHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hmodel, Category.assoc, hQH, ← Category.assoc]

/-- First-degree canonical derived cohomology is computed by the earned native kernel comparison. -/
def canonicalFirstRetainedDegreeIso
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    (H n).obj (RF.obj (DerivedCategory.Q.obj K)) ≅ F.obj (K.homology n) :=
  (canonicalBoundedCoefficientHomologyIso F K n n).symm ≪≫
    CochainComplex.nativeBoundedLeftExactFirstDegreeIso F K n

/-- The actual canonical derived image of the original smart lower-truncation projection. -/
def canonicalBoundedTruncationHomologyMap (K : CochainComplex C ℤ) (n : ℤ) :
    (H n).obj (RF.obj (DerivedCategory.Q.obj K)) ⟶
      (H n).obj (RF.obj (DerivedCategory.Q.obj (K.truncGE n))) :=
  (H n).map (RF.map (DerivedCategory.Q.map (K.πTruncGE n)))

/-- The actual canonical vertical truncation map; the inverse target comparisons are earned. -/
def canonicalBoundedVerticalTruncationMap
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (H n).obj (RF.obj (DerivedCategory.Q.obj K)) ⟶ F.obj (K.homology n) :=
  canonicalBoundedTruncationHomologyMap F K n ≫
    (canonicalFirstRetainedDegreeIso F (K.truncGE n) n).hom ≫
      F.map (CochainComplex.retainedTruncationHomologyIso K n).inv

/-- After the actual derived comparison, the construction is literally the native model truncation map. -/
theorem canonicalBoundedVerticalTruncationMap_model
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (canonicalBoundedCoefficientHomologyIso F K b n).hom ≫
        canonicalBoundedVerticalTruncationMap F K b n =
      CochainComplex.nativeBoundedVerticalTruncationMap F K b n := by
  rw [canonicalBoundedVerticalTruncationMap, canonicalBoundedTruncationHomologyMap,
    ← Category.assoc, ← canonicalBoundedCoefficientHomologyIso_naturality]
  simp only [canonicalFirstRetainedDegreeIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Equality of actual maps with the original left-exact model comparison. -/
theorem canonicalBoundedVerticalTruncationMap_homologyComparison
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (canonicalBoundedCoefficientHomologyIso F K b n).hom ≫
        canonicalBoundedVerticalTruncationMap F K b n =
      CochainComplex.nativeBoundedLeftExactHomologyEdge F K b n := by
  rw [canonicalBoundedVerticalTruncationMap_model,
    CochainComplex.nativeBoundedVerticalTruncationMap_eq_homologyComparison]

/-- The actual canonical unit from termwise coefficients gives the original homology comparison. -/
theorem canonicalBoundedVerticalTruncationMap_unit
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    canonicalCochainCohomologyUnit F K n ≫ canonicalBoundedVerticalTruncationMap F K b n =
      HomologicalComplex.leftExactHomologyEdge (ComplexShape.up ℤ) F K n := by
  rw [← canonicalBoundedCoefficientHomologyIso_unit F K b n, Category.assoc,
    canonicalBoundedVerticalTruncationMap_homologyComparison,
    CochainComplex.nativeBoundedLeftExactHomologyEdge_unit]

/-- Naturality is an equality of the actual canonical derived and cohomology maps. -/
theorem canonicalBoundedVerticalTruncationMap_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    (H n).map (RF.map (DerivedCategory.Q.map f)) ≫
        canonicalBoundedVerticalTruncationMap F L c n =
      canonicalBoundedVerticalTruncationMap F K b n ≫ F.map (homologyMap f n) := by
  apply (cancel_epi (canonicalBoundedCoefficientHomologyIso F K b n).hom).mp
  rw [← Category.assoc, ← canonicalBoundedCoefficientHomologyIso_naturality,
    Category.assoc, canonicalBoundedVerticalTruncationMap_homologyComparison,
    ← Category.assoc, canonicalBoundedVerticalTruncationMap_homologyComparison]
  exact CochainComplex.nativeBoundedLeftExactHomologyEdge_naturality F f b c n

/-- A different true lower bound gives the identical canonical map. -/
theorem canonicalBoundedVerticalTruncationMap_lowerBound_independent
    (K : CochainComplex C ℤ) (b c n : ℤ) [K.IsGE b] [K.IsGE c] :
    canonicalBoundedVerticalTruncationMap F K b n = canonicalBoundedVerticalTruncationMap F K c n := by
  have h := canonicalBoundedVerticalTruncationMap_naturality F (𝟙 K) b c n
  simpa only [DerivedCategory.Q.map_id, RF.map_id, (H n).map_id,
    homologyMap_id, F.map_id, Category.id_comp, Category.comp_id] using h.symm

/-- In the first retained degree the same canonical map is the earned comparison isomorphism. -/
theorem canonicalBoundedVerticalTruncationMap_firstDegree
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    canonicalBoundedVerticalTruncationMap F K n n = (canonicalFirstRetainedDegreeIso F K n).hom := by
  apply (cancel_epi (canonicalBoundedCoefficientHomologyIso F K n n).hom).mp
  rw [canonicalBoundedVerticalTruncationMap_homologyComparison]
  simp only [canonicalFirstRetainedDegreeIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    CochainComplex.nativeBoundedLeftExactFirstDegreeIso_hom]

theorem canonicalFirstRetainedDegreeIso_naturality
    {K L : CochainComplex C ℤ} (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n] (f : K ⟶ L) :
    (H n).map (RF.map (DerivedCategory.Q.map f)) ≫ (canonicalFirstRetainedDegreeIso F L n).hom =
      (canonicalFirstRetainedDegreeIso F K n).hom ≫ F.map (homologyMap f n) := by
  rw [← canonicalBoundedVerticalTruncationMap_firstDegree,
    ← canonicalBoundedVerticalTruncationMap_firstDegree]
  exact canonicalBoundedVerticalTruncationMap_naturality F f n n n

/-- At a single object in degree `n`, canonical derived cohomology is the original coefficient object. -/
def canonicalBoundedSingleHomologyIso (A : C) (n : ℤ) :
    (H n).obj (RF.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C n).obj A))) ≅ F.obj A :=
  canonicalFirstRetainedDegreeIso F ((CochainComplex.singleFunctor C n).obj A) n ≪≫
    F.mapIso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n A)

/-- The single-object comparison retains the actual original coefficient unit. -/
theorem canonicalBoundedSingleHomologyIso_unit (A : C) (n : ℤ) :
    canonicalCochainCohomologyUnit F ((CochainComplex.singleFunctor C n).obj A) n ≫
        (canonicalBoundedSingleHomologyIso F A n).hom =
      (CochainComplex.leftExactFirstRetainedDegreeIso F
        ((CochainComplex.singleFunctor C n).obj A) n).hom ≫
        F.map (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n A).hom := by
  rw [← canonicalBoundedCoefficientHomologyIso_unit F _ n n]
  simp only [canonicalBoundedSingleHomologyIso, canonicalFirstRetainedDegreeIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [CochainComplex.nativeBoundedLeftExactFirstDegreeIso_hom,
    CochainComplex.nativeBoundedLeftExactHomologyEdge_unit]
  rfl

/-- The single-object comparison retains each actual coefficient morphism. -/
theorem canonicalBoundedSingleHomologyIso_naturality (n : ℤ) {A B : C} (f : A ⟶ B) :
    (H n).map (RF.map (DerivedCategory.Q.map ((CochainComplex.singleFunctor C n).map f))) ≫
        (canonicalBoundedSingleHomologyIso F B n).hom =
      (canonicalBoundedSingleHomologyIso F A n).hom ≫ F.map f := by
  rw [canonicalBoundedSingleHomologyIso, canonicalBoundedSingleHomologyIso]
  simp only [Iso.trans_hom]
  rw [← Category.assoc, canonicalFirstRetainedDegreeIso_naturality,
    Category.assoc, ← F.map_comp, singleObjHomologySelfIso_hom_naturality,
    F.map_comp, ← Category.assoc]

/-- Actual termwise cohomology of a single object, normalized by its original homology chart. -/
def naiveSingleFirstDegreeHomologyIso (A : C) (n : ℤ) :
    (Fc.obj ((CochainComplex.singleFunctor C n).obj A)).homology n ≅ F.obj A :=
  CochainComplex.leftExactFirstRetainedDegreeIso F ((CochainComplex.singleFunctor C n).obj A) n ≪≫
    F.mapIso (singleObjHomologySelfIso (ComplexShape.up ℤ) n A)

/-- The single-object canonical unit is the actual derived unit from termwise coefficients. -/
def canonicalBoundedSingleUnit (A : C) (n : ℤ) :
    F.obj A ⟶ (H n).obj (RF.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C n).obj A))) :=
  (naiveSingleFirstDegreeHomologyIso F A n).inv ≫
    canonicalCochainCohomologyUnit F ((CochainComplex.singleFunctor C n).obj A) n

theorem canonicalBoundedSingleUnit_comp_comparison (A : C) (n : ℤ) :
    canonicalBoundedSingleUnit F A n ≫ (canonicalBoundedSingleHomologyIso F A n).hom = 𝟙 (F.obj A) := by
  rw [canonicalBoundedSingleUnit, Category.assoc, canonicalBoundedSingleHomologyIso_unit]
  exact (naiveSingleFirstDegreeHomologyIso F A n).inv_hom_id

theorem canonicalBoundedSingleUnit_eq_comparison_inv (A : C) (n : ℤ) :
    canonicalBoundedSingleUnit F A n = (canonicalBoundedSingleHomologyIso F A n).inv := by
  apply (cancel_mono (canonicalBoundedSingleHomologyIso F A n).hom).mp
  rw [canonicalBoundedSingleUnit_comp_comparison, Iso.inv_hom_id]

/-- A coefficient map between true single objects is read literally after the actual derived units/comparisons. -/
theorem canonicalBoundedSingleUnit_map_comparison
    (n : ℤ) {A B : C} (f : A ⟶ B) :
    canonicalBoundedSingleUnit F A n ≫
        (H n).map (RF.map (DerivedCategory.Q.map ((CochainComplex.singleFunctor C n).map f))) ≫
          (canonicalBoundedSingleHomologyIso F B n).hom = F.map f := by
  rw [Category.assoc, canonicalBoundedSingleHomologyIso_naturality,
    ← Category.assoc, canonicalBoundedSingleUnit_comp_comparison, Category.id_comp]

end CategoryTheory.Functor
