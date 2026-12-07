/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalCompositeComplexUnits

/-!
# Coefficient naturality of sequential derived units and shifted tails

Two actual additive coefficient transformations induce the two native derived
transformations. Their whiskered composite is the map between the sequential
derived functors. The original cochain and shifted-truncation units commute
with this same map. The connecting homomorphisms retain coefficient naturality
through the native shift-compatible triangle map.

Finite-CD estimates are supplied independently for all coefficient functors
whose projection comparisons are used. An additive transformation alone does
not transport a cohomological-dimension estimate.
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
  {F F' : C ⥤ D} [F.Additive] [F'.Additive]
  {G G' : D ⥤ E} [G.Additive] [G'.Additive] (τ : F ⟶ F') (σ : G ⟶ G')

local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "RF'" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F'.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D
  (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "RG'" => HomotopyCategory.KInjectiveResolution.totalRightDerived D
  (G'.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)
local notation "F'c" => F'.mapHomologicalComplex (.up ℤ)
local notation "Gc" => G.mapHomologicalComplex (.up ℤ)
local notation "τc" => τ.mapHomologicalComplex (.up ℤ)
local notation "σc" => σ.mapHomologicalComplex (.up ℤ)
local notation "H" => DerivedCategory.homologyFunctor E
local notation "tC" => DerivedCategory.TStructure.t (C := C)

/-- The actual native coefficient maps between both stages of sequential derivation. -/
def canonicalSequentialRightDerivedCoefficientMap :
    canonicalSequentialRightDerivedFunctor F G ⟶ canonicalSequentialRightDerivedFunctor F' G' :=
  whiskerRight τ.canonicalTotalRightDerivedCoefficientMap RG ≫
    whiskerLeft RF' σ.canonicalTotalRightDerivedCoefficientMap

instance canonicalSequentialRightDerivedCoefficientMap_commShift :
    (canonicalSequentialRightDerivedCoefficientMap τ σ).CommShift ℤ := by
  dsimp only [canonicalSequentialRightDerivedCoefficientMap]
  infer_instance

/-- The ordinary coefficient composite is formed from the same two original transformations. -/
def canonicalCompositeCoefficientMap : F ⋙ G ⟶ F' ⋙ G' :=
  whiskerRight τ G ≫ whiskerLeft F' σ

/-- The actual cochain-composition chart commutes with the original coefficient maps. -/
theorem canonicalCompositeCoefficientMap_cochain_chart (K : CochainComplex C ℤ) :
    DerivedCategory.Q.map
        (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app K) ≫
        DerivedCategory.Q.map
          ((mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G')) (.up ℤ)).inv.app K) =
      DerivedCategory.Q.map
          ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K) ≫
        DerivedCategory.Q.map (Gc.map (τc.app K)) ≫
        DerivedCategory.Q.map (σc.app (F'c.obj K)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext n
  simp [canonicalCompositeCoefficientMap, mapHomologicalComplexCompIso,
    NatIso.mapHomologicalComplex, NatTrans.mapHomologicalComplex,
    whiskerRight_app, whiskerLeft_app]

/-- Both original cochain units are preserved by the actual two-stage coefficient transformation. -/
@[reassoc]
theorem canonicalCompositeComplexUnit_coefficient_naturality
    (K : CochainComplex C ℤ) :
    DerivedCategory.Q.map
        (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app K) ≫
        canonicalCompositeComplexUnit F' G' K =
      canonicalCompositeComplexUnit F G K ≫
        (canonicalSequentialRightDerivedCoefficientMap τ σ).app (DerivedCategory.Q.obj K) := by
  dsimp only [canonicalCompositeComplexUnit]
  rw [← Category.assoc, canonicalCompositeCoefficientMap_cochain_chart]
  simp only [Category.assoc]
  rw [σ.canonicalTotalRightDerivedComplexUnit_coefficient_naturality_assoc,
    canonicalComplexUnit_original_map_square_assoc,
    ← σ.canonicalTotalRightDerivedCoefficientMap.naturality,
    ← RG.map_comp_assoc, τ.canonicalTotalRightDerivedComplexUnit_coefficient_naturality,
    RG.map_comp]
  simp only [canonicalSequentialRightDerivedCoefficientMap,
    NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Category.assoc]

/-- The same coefficient transformation commutes with the literal shift-first tail unit. -/
@[reassoc]
theorem canonicalCompositeShiftedTailComplexUnit_coefficient_naturality
    (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.map
        (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app
          ((A⟦s⟧).truncLE b)) ≫
        canonicalCompositeShiftedTailComplexUnit F' G' A s b =
      canonicalCompositeShiftedTailComplexUnit F G A s b ≫
        (canonicalSequentialRightDerivedCoefficientMap τ σ).app
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj
            (DerivedCategory.Q.obj A)) := by
  dsimp only [canonicalCompositeShiftedTailComplexUnit]
  rw [← Category.assoc, canonicalCompositeComplexUnit_coefficient_naturality,
    Category.assoc, (canonicalSequentialRightDerivedCoefficientMap τ σ).naturality]
  simp only [Category.assoc]

/-- The actual coefficient maps commute with the connecting map of the native shifted sequence. -/
@[reassoc]
theorem canonicalSequentialShiftedTailConnecting_coefficient_naturality
    (A : DerivedCategory C) (s b n : ℤ) :
    (H n).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app
        ((tC.truncGT b).obj (A⟦s⟧))) ≫
        (canonicalSequentialRightDerivedFunctor F' G').shiftedTruncationConnecting A s b n =
      (canonicalSequentialRightDerivedFunctor F G).shiftedTruncationConnecting A s b n ≫
        (H (n + 1)).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app
          ((tC.truncLE b).obj (A⟦s⟧))) :=
  shiftedTruncationConnecting_coefficient_naturality
    (canonicalSequentialRightDerivedCoefficientMap τ σ) A s b n

/-- Independently earned projection comparisons retain both original coefficient transformations. -/
@[reassoc]
theorem canonicalSequentialShiftedTailProjectionIso_coefficient_naturality
    (A : DerivedCategory C) (s b : ℤ) (dF dG dF' dG' : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (hF' : F'.RightDerivedVanishingAbove dF') (hG' : G'.RightDerivedVanishingAbove dG')
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n)
    (hn' : b + ((dF' + dG' : ℕ) : ℤ) < n) :
    (H n).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app (A⟦s⟧)) ≫
        (canonicalSequentialShiftedTailProjectionIso F' G' A s b dF' dG' hF' hG' n hn').hom =
      (canonicalSequentialShiftedTailProjectionIso F G A s b dF dG hF hG n hn).hom ≫
        (H n).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app
          ((tC.truncGT b).obj (A⟦s⟧))) := by
  change (H n).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app (A⟦s⟧)) ≫
      (H n).map ((canonicalSequentialRightDerivedFunctor F' G').shiftedTruncationProjection A s b) =
    (H n).map ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A s b) ≫
      (H n).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app
        ((tC.truncGT b).obj (A⟦s⟧)))
  simpa only [Functor.map_comp] using
    congrArg (H n).map (shiftedTruncationProjection_coefficient_naturality
      (canonicalSequentialRightDerivedCoefficientMap τ σ) A s b)

end CategoryTheory.Functor
