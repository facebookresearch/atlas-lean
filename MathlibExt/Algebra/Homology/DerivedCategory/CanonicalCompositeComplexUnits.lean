/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedCompositionModels

/-!
# The original cochain units under sequential canonical derivation

The unit for sequential derivation first uses the actual unit of G on the
termwise F-image, then the actual G-derived image of F's unit. The native
coefficient-composition isomorphism supplies the original source type. The
universal derived-composition comparison preserves this exact unit.

Original cochain morphisms commute with the same maps. On shifted upper
truncations the native source chart retains the literal shift-first input and
its actual inclusion, with no exactness assumption on either coefficient
functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD uE vE wE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "qD" => HomotopyCategory.quotient D (.up ℤ)
local notation "qE" => HomotopyCategory.quotient E (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "LE" => (DerivedCategory.Qh : HomotopyCategory E (.up ℤ) ⥤ DerivedCategory E)
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)
local notation "Gc" => G.mapHomologicalComplex (.up ℤ)
local notation "FGc" => (F ⋙ G).mapHomologicalComplex (.up ℤ)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ LD)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D
  (G.mapHomotopyCategory (.up ℤ) ⋙ LE)
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C
  (F.mapHomotopyCategory (.up ℤ) ⋙ LD)
local notation "ηG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit D
  (G.mapHomotopyCategory (.up ℤ) ⋙ LE)
local notation "eC" => mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)

/-- The existing canonical cochain unit commutes with the original cochain map. -/
@[reassoc]
theorem canonicalComplexUnit_original_map_square
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    DerivedCategory.Q.map (Fc.map f) ≫ F.canonicalTotalRightDerivedComplexUnit L =
      F.canonicalTotalRightDerivedComplexUnit K ≫ RF.map (DerivedCategory.Q.map f) := by
  have hc := (DerivedCategory.quotientCompQhIso D).inv.naturality (Fc.map f)
  have hs := (DerivedCategory.quotientCompQhIso C).hom.naturality f
  have hη := ηF.naturality (qC.map f)
  dsimp only [canonicalTotalRightDerivedComplexUnit]
  rw [← Category.assoc, hc, Category.assoc, hη, Category.assoc,
    ← RF.map_comp, hs, RF.map_comp]
  simp only [Category.assoc]

/-- Both original canonical units, composed through the actual coefficient-composition chart. -/
def canonicalCompositeComplexUnit (K : CochainComplex C ℤ) :
    DerivedCategory.Q.obj (FGc.obj K) ⟶
      (canonicalSequentialRightDerivedFunctor F G).obj (DerivedCategory.Q.obj K) :=
  DerivedCategory.Q.map (eC.inv.app K) ≫
    G.canonicalTotalRightDerivedComplexUnit (Fc.obj K) ≫
      RG.map (F.canonicalTotalRightDerivedComplexUnit K)

/-- The intermediate quotient/localization chart cancels in the actual composed unit. -/
theorem canonicalCompositeComplexUnit_expansion (K : CochainComplex C ℤ) :
    canonicalCompositeComplexUnit F G K =
      DerivedCategory.Q.map (eC.inv.app K) ≫
        (DerivedCategory.quotientCompQhIso E).inv.app (Gc.obj (Fc.obj K)) ≫
        ηG.app (qD.obj (Fc.obj K)) ≫ RG.map (ηF.app (qC.obj K)) ≫
        RG.map (RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K)) := by
  dsimp only [canonicalCompositeComplexUnit, canonicalTotalRightDerivedComplexUnit]
  simp only [Functor.map_comp, Category.assoc]
  rw [← RG.map_comp_assoc, Iso.hom_inv_id_app, RG.map_id, Category.id_comp]

/-- The native composition comparison reads the same actual original cochain unit. -/
@[reassoc]
theorem canonicalRightDerivedCompositionMap_cochain_unit (K : CochainComplex C ℤ) :
    (F ⋙ G).canonicalTotalRightDerivedComplexUnit K ≫
        (canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K) =
      canonicalCompositeComplexUnit F G K := by
  let χ := (DerivedCategory.quotientCompQhIso C).hom.app K
  let eH := mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)
  have he : eH.inv.app (qC.obj K) = qE.map (eC.inv.app K) := rfl
  have hn := (canonicalRightDerivedCompositionMap F G).naturality χ
  have hu := canonicalRightDerivedCompositionMap_unit F G (qC.obj K)
  have hc := (DerivedCategory.quotientCompQhIso E).inv.naturality (eC.inv.app K)
  rw [canonicalCompositeComplexUnit_expansion]
  dsimp only [canonicalTotalRightDerivedComplexUnit]
  rw [Category.assoc, Category.assoc, hn,
    canonicalRightDerivedCompositionMap_unit_assoc, he]
  rw [← (DerivedCategory.quotientCompQhIso E).inv.naturality_assoc (eC.inv.app K)]
  simp only [Functor.comp_map, Category.assoc]

/-- An original cochain map is read by the same sequential derived unit. -/
@[reassoc]
theorem canonicalCompositeComplexUnit_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    DerivedCategory.Q.map (FGc.map f) ≫ canonicalCompositeComplexUnit F G L =
      canonicalCompositeComplexUnit F G K ≫
        (canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f) := by
  rw [← canonicalRightDerivedCompositionMap_cochain_unit,
    ← canonicalRightDerivedCompositionMap_cochain_unit, ← Category.assoc,
    canonicalComplexUnit_original_map_square, Category.assoc,
    (canonicalRightDerivedCompositionMap F G).naturality]
  simp only [Category.assoc]

/-- The literal cochain shift-first upper tail carries the same two-step unit. -/
def canonicalCompositeShiftedTailComplexUnit (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.obj (FGc.obj ((A⟦s⟧).truncLE b)) ⟶
      (canonicalSequentialRightDerivedFunctor F G).obj
        ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj
          (DerivedCategory.Q.obj A)) :=
  canonicalCompositeComplexUnit F G ((A⟦s⟧).truncLE b) ≫
    (canonicalSequentialRightDerivedFunctor F G).map
      (CochainComplex.shiftedUpperTruncationDerivedIso A s b).hom

/-- The original shift-then-truncation map preserves these same actual units. -/
@[reassoc]
theorem canonicalCompositeShiftedTailComplexUnit_naturality
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    DerivedCategory.Q.map (FGc.map ((CochainComplex.shiftedUpperTruncationFunctor C s b).map f)) ≫
        canonicalCompositeShiftedTailComplexUnit F G B s b =
      canonicalCompositeShiftedTailComplexUnit F G A s b ≫
        (canonicalSequentialRightDerivedFunctor F G).map
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).map
            (DerivedCategory.Q.map f)) := by
  dsimp only [canonicalCompositeShiftedTailComplexUnit]
  rw [← Category.assoc, canonicalCompositeComplexUnit_naturality,
    Category.assoc, ← Functor.map_comp,
    CochainComplex.shiftedUpperTruncationDerivedIso_naturality, Functor.map_comp]
  simp only [Category.assoc]

/-- The actual composed unit retains the original smart-truncation inclusion. -/
@[reassoc]
theorem canonicalCompositeComplexUnit_tail_inclusion
    (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.map (FGc.map ((A⟦s⟧).ιTruncLE b)) ≫
        canonicalCompositeComplexUnit F G (A⟦s⟧) ≫
        (canonicalSequentialRightDerivedFunctor F G).map
          ((DerivedCategory.Q.commShiftIso s).hom.app A) =
      canonicalCompositeShiftedTailComplexUnit F G A s b ≫
        (canonicalSequentialRightDerivedFunctor F G).shiftedTruncationInjection
          (DerivedCategory.Q.obj A) s b := by
  rw [← Category.assoc, canonicalCompositeComplexUnit_naturality, Category.assoc,
    ← Functor.map_comp, ← CochainComplex.shiftedUpperTruncationDerivedIso_inclusion,
    Functor.map_comp]
  simp only [canonicalCompositeShiftedTailComplexUnit, Category.assoc]

end CategoryTheory.Functor
