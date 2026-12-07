/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckCompositionCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedUpperTruncationComparison

/-!
# Actual composite amplitude and literal truncation-unit interfaces

The bounded native composition comparison is earned from the actual
injective-to-ordinary-acyclic condition. It transports the sequential upper
bound to the actual derived coefficient composite. The literal shifted upper
tail retains its lower bound only when the original source actually has one.
The cochain unit square itself requires no lower bound and uses the original
truncation map and the native composition comparison.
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
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

local notation "RFG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  ((F ⋙ G).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "FGc" => (F ⋙ G).mapHomologicalComplex (.up ℤ)
local notation "tC" => DerivedCategory.TStructure.t (C := C)

/-- The actual cohomological lower bound makes the original derived input a native Plus object. -/
theorem grothendieckActualCompositeComparison_isIso
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (a : ℤ) [A.IsGE a] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app A) :=
  grothendieck_composition_isIso_onPlus F G hFG ⟨A, ⟨a, inferInstance⟩⟩

/-- The actual constructed comparison transports the earned sequential amplitude on this bounded input. -/
theorem grothendieckActualComposite_bound_from_comparison
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (a b : ℤ)
    [A.IsGE a] [A.IsLE b] (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj A).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI := grothendieckActualCompositeComparison_isIso F G hFG A a
  letI := canonicalSequentialRightDerived_isLE F G A b dF dG hF hG
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (asIso ((canonicalRightDerivedCompositionMap F G).app A)).symm _

/-- Native shift and truncation earn the actual lower support needed for the literal tail comparison. -/
theorem grothendieckActualShiftedTailComparison_isIso
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (a s b : ℤ) [A.IsGE a] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app ((tC.truncLE b).obj (A⟦s⟧))) := by
  letI : (A⟦s⟧).IsGE (a - s) := tC.isGE_shift A a s (a - s) (by omega)
  letI : ((tC.truncLE b).obj (A⟦s⟧)).IsGE (a - s) := by
    dsimp only [Triangulated.TStructure.truncLE]
    infer_instance
  exact grothendieckActualCompositeComparison_isIso F G hFG _ (a - s)

/-- The input upper bound is earned by native truncation before the comparison transports the composite bound. -/
theorem grothendieckActualShiftedTail_bound_from_comparison
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (a s b : ℤ) [A.IsGE a]
    (dF dG : ℕ) (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj ((tC.truncLE b).obj (A⟦s⟧))).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI := grothendieckActualShiftedTailComparison_isIso F G hFG A a s b
  letI := canonicalSequentialShiftedTail_isLE F G A s b dF dG hF hG
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (asIso ((canonicalRightDerivedCompositionMap F G).app ((tC.truncLE b).obj (A⟦s⟧)))).symm _

/-- The original cochain unit of the actual ordinary composite on the literal shifted upper truncation. -/
def grothendieckActualCompositeTruncatedUnit (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.obj (FGc.obj ((A⟦s⟧).truncLE b)) ⟶
      RFG.obj ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj
        (DerivedCategory.Q.obj A)) :=
  (F ⋙ G).canonicalTotalRightDerivedComplexUnit ((A⟦s⟧).truncLE b) ≫
    RFG.map (CochainComplex.shiftedUpperTruncationDerivedIso A s b).hom

/-- The native composition comparison reads that exact original unit as the two-stage unit. -/
@[reassoc]
theorem grothendieckActualCompositeTruncatedUnit_comparison_square
    (A : CochainComplex C ℤ) (s b : ℤ) :
    grothendieckActualCompositeTruncatedUnit F G A s b ≫
        (canonicalRightDerivedCompositionMap F G).app
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj (DerivedCategory.Q.obj A)) =
      canonicalCompositeShiftedTailComplexUnit F G A s b := by
  dsimp only [grothendieckActualCompositeTruncatedUnit, canonicalCompositeShiftedTailComplexUnit]
  rw [Category.assoc, (canonicalRightDerivedCompositionMap F G).naturality,
    ← Category.assoc, canonicalRightDerivedCompositionMap_cochain_unit]

/-- Original cochain maps retain this actual composite unit and its native shifted-truncation chart. -/
@[reassoc]
theorem grothendieckActualCompositeTruncatedUnit_naturality
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    DerivedCategory.Q.map (FGc.map ((CochainComplex.shiftedUpperTruncationFunctor C s b).map f)) ≫
        grothendieckActualCompositeTruncatedUnit F G B s b =
      grothendieckActualCompositeTruncatedUnit F G A s b ≫
        RFG.map ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).map (DerivedCategory.Q.map f)) := by
  dsimp only [grothendieckActualCompositeTruncatedUnit]
  rw [← Category.assoc, canonicalComplexUnit_original_map_square, Category.assoc,
    ← RFG.map_comp, CochainComplex.shiftedUpperTruncationDerivedIso_naturality, RFG.map_comp]
  simp only [Category.assoc]

/-- The old injective-preservation hypothesis remains the same bounded comparison specialization. -/
theorem grothendieckActualCompositeComparison_injective_specialization
    (hInj : ∀ I : C, Injective I → Injective (F.obj I))
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsGE a] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K)) :=
  grothendieck_composition_isIso_bounded_cochain F G
    (injectivesMapToRightAcyclic_of_preserves_injectives F G hInj) K a

end CategoryTheory.Functor
