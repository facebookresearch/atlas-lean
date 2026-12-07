/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalCompositeCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedShiftedTruncationSequenceComparison

/-!
# Sequential bounded and total derived computations

The two actual public bounded-to-total comparisons give comparison for their
sequential functors. Their units are composed in the same order as the original
cochain units. Coefficient transformations preserve this computation through
the same native natural transformations.

For a genuinely bounded-below input, the native bounded truncation triangle
compares to the literal full-derived shifted triangle. The inclusion's actual
shift comparison remains in the third map, so the comparison preserves the
connecting homomorphism as well as the original projection.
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

local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D
  (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "PC" => (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
local notation "PD" => (DerivedCategory.Plus.ι : DerivedCategory.Plus D ⥤ DerivedCategory D)
local notation "PE" => (DerivedCategory.Plus.ι : DerivedCategory.Plus E ⥤ DerivedCategory E)
local notation "H" => DerivedCategory.homologyFunctor E

/-- Sequential application of the two actual native bounded derived functors. -/
abbrev canonicalSequentialRightDerivedPlusIntoFull :
    DerivedCategory.Plus C ⥤ DerivedCategory E :=
  F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⋙ PE

/-- Composition of the existing actual bounded-to-total comparisons. -/
def canonicalSequentialRightDerivedPlusTotalIso :
    canonicalSequentialRightDerivedPlusIntoFull F G ≅
      PC ⋙ canonicalSequentialRightDerivedFunctor F G :=
  isoWhiskerLeft F.rightDerivedFunctorPlus G.rightDerivedFunctorPlusTotalIso ≪≫
    (associator F.rightDerivedFunctorPlus PD RG).symm ≪≫
    isoWhiskerRight F.rightDerivedFunctorPlusTotalIso RG ≪≫
    associator PC RF RG

instance canonicalSequentialRightDerivedPlusTotalIso_commShift :
    NatTrans.CommShift (canonicalSequentialRightDerivedPlusTotalIso F G).hom ℤ := by
  dsimp only [canonicalSequentialRightDerivedPlusTotalIso]
  infer_instance

/-- The component reads the second unit comparison followed by the mapped first comparison. -/
theorem canonicalSequentialRightDerivedPlusTotalIso_hom_app (A : DerivedCategory.Plus C) :
    (canonicalSequentialRightDerivedPlusTotalIso F G).hom.app A =
      G.rightDerivedFunctorPlusTotalIso.hom.app (F.rightDerivedFunctorPlus.obj A) ≫
        RG.map (F.rightDerivedFunctorPlusTotalIso.hom.app A) := by
  simp only [canonicalSequentialRightDerivedPlusTotalIso, Iso.trans_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app, whiskerLeft_app,
    whiskerRight_app, associator_hom_app, associator_inv_app, Category.comp_id, Category.id_comp]

/-- Every bounded original morphism is read by the same actual sequential comparison. -/
@[reassoc]
theorem canonicalSequentialRightDerivedPlusTotalIso_naturality
    {A B : DerivedCategory.Plus C} (f : A ⟶ B) :
    PE.map (G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlus.map f)) ≫
        (canonicalSequentialRightDerivedPlusTotalIso F G).hom.app B =
      (canonicalSequentialRightDerivedPlusTotalIso F G).hom.app A ≫
        (canonicalSequentialRightDerivedFunctor F G).map (PC.map f) :=
  (canonicalSequentialRightDerivedPlusTotalIso F G).hom.naturality f

/-- The same sequential comparison computes cohomology on the bounded input. -/
def canonicalSequentialRightDerivedPlusCohomologyIso
    (A : DerivedCategory.Plus C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E n).obj
        (G.rightDerivedFunctorPlus.obj (F.rightDerivedFunctorPlus.obj A)) ≅
      (H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj A.obj) :=
  (H n).mapIso ((canonicalSequentialRightDerivedPlusTotalIso F G).app A)

/-- The actual native bounded triangle is mapped by the sequential bounded functor. -/
def canonicalSequentialBoundedShiftedTriangle (A : DerivedCategory.Plus C) (s b : ℤ) :
    Triangle (DerivedCategory E) :=
  (canonicalSequentialRightDerivedPlusIntoFull F G).mapTriangle.obj
    (DerivedCategory.Plus.shiftedTruncationTriangle A s b)

/-- The actual comparison preserves both units and the same bounded truncation triangle. -/
def canonicalSequentialBoundedShiftedTriangleIso
    (A : DerivedCategory.Plus C) (s b : ℤ) :
    canonicalSequentialBoundedShiftedTriangle F G A s b ≅
      (canonicalSequentialRightDerivedFunctor F G).shiftedTruncationTriangle A.obj s b :=
  (mapTriangleIso (canonicalSequentialRightDerivedPlusTotalIso F G)).app
      (DerivedCategory.Plus.shiftedTruncationTriangle A s b) ≪≫
    (mapTriangleCompIso PC (canonicalSequentialRightDerivedFunctor F G)).app
      (DerivedCategory.Plus.shiftedTruncationTriangle A s b) ≪≫
    (canonicalSequentialRightDerivedFunctor F G).mapTriangle.mapIso
      (DerivedCategory.Plus.shiftedTruncationInclusionTriangleIso A s b)

/-- The bounded connecting map becomes the same actual sequential total connecting map. -/
@[reassoc]
theorem canonicalSequentialBoundedConnecting_total_square
    (A : DerivedCategory.Plus C) (s b n : ℤ) :
    (H n).map ((canonicalSequentialRightDerivedPlusTotalIso F G).hom.app
        (DerivedCategory.Plus.shiftedTruncationUpper A s b)) ≫
        (canonicalSequentialRightDerivedFunctor F G).shiftedTruncationConnecting A.obj s b n =
      DerivedCategory.HomologySequence.δ (canonicalSequentialBoundedShiftedTriangle F G A s b)
        n (n + 1) rfl ≫
        (H (n + 1)).map ((canonicalSequentialRightDerivedPlusTotalIso F G).hom.app
          (DerivedCategory.Plus.shiftedTruncationTail A s b)) := by
  have h := DerivedCategory.HomologySequence.connecting_naturality
    (canonicalSequentialBoundedShiftedTriangleIso F G A s b).hom n (n + 1) rfl
  simpa [canonicalSequentialBoundedShiftedTriangleIso, mapTriangleIso,
    mapTriangleCompIso, DerivedCategory.Plus.shiftedTruncationInclusionTriangleIso] using h

/-- The bounded original projection inherits the same earned composed finite-CD comparison. -/
theorem canonicalSequentialBoundedProjection_isIso
    (A : DerivedCategory.Plus C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    IsIso ((H n).map (PE.map (G.rightDerivedFunctorPlus.map
      (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.shiftedTruncationProjection A s b))))) :=
  (NatIso.isIso_map_iff
    (isoWhiskerRight (canonicalSequentialRightDerivedPlusTotalIso F G) (H n))
    (DerivedCategory.Plus.shiftedTruncationProjection A s b)).2
      (canonicalSequentialShiftedTail_projection_isIso F G A.obj s b dF dG hF hG n hn)

variable {F G} {F' : C ⥤ D} [F'.Additive] {G' : D ⥤ E} [G'.Additive]
  (τ : F ⟶ F') (σ : G ⟶ G')

/-- The actual native bounded coefficient maps at the two stages. -/
def canonicalSequentialRightDerivedPlusCoefficientMap :
    canonicalSequentialRightDerivedPlusIntoFull F G ⟶
      canonicalSequentialRightDerivedPlusIntoFull F' G' :=
  whiskerRight τ.rightDerivedFunctorPlus (G.rightDerivedFunctorPlus ⋙ PE) ≫
    whiskerLeft F'.rightDerivedFunctorPlus (whiskerRight σ.rightDerivedFunctorPlus PE)

/-- Both actual coefficient transformations preserve the sequential bounded-to-total computation. -/
@[reassoc]
theorem canonicalSequentialRightDerivedPlusTotalIso_coefficient_naturality
    (A : DerivedCategory.Plus C) :
    (canonicalSequentialRightDerivedPlusCoefficientMap τ σ).app A ≫
        (canonicalSequentialRightDerivedPlusTotalIso F' G').hom.app A =
      (canonicalSequentialRightDerivedPlusTotalIso F G).hom.app A ≫
        (canonicalSequentialRightDerivedCoefficientMap τ σ).app A.obj := by
  dsimp only [canonicalSequentialRightDerivedPlusCoefficientMap,
    canonicalSequentialRightDerivedCoefficientMap, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, Functor.comp_map]
  rw [canonicalSequentialRightDerivedPlusTotalIso_hom_app,
    canonicalSequentialRightDerivedPlusTotalIso_hom_app]
  simp only [Category.assoc]
  rw [σ.canonicalBoundedTotalComparison_coefficient_naturality_app_assoc,
    G.rightDerivedFunctorPlusTotalIso.hom.naturality_assoc,
    ← σ.canonicalTotalRightDerivedCoefficientMap.naturality,
    ← RG.map_comp_assoc, τ.canonicalBoundedTotalComparison_coefficient_naturality_app,
    RG.map_comp]
  simp only [Category.assoc]

end CategoryTheory.Functor
