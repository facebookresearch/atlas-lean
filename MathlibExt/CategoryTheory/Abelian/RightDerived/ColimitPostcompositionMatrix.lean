/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ColimitComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionConnecting
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Canonical derived-colimit comparison under exact target functors

The canonical comparison for R^nF commutes with exact target postcomposition.
Its horizontal arrows are the original native colimit comparisons, which need
not be invertible. The vertical arrows are earned from the ordinary derived
postcomposition Iso and actual preservation of the specified colimits by G.

The matrix is natural in input diagrams and target transformations. Two exact
targets give the same two-step matrix, and the original connecting map is
retained on an actual short exact input colimit. No right-derived-colimit
exchange, target faithfulness or chosen matrix equality is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE uA vA

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [HasColimitsOfShape J C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasColimitsOfShape J D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasColimitsOfShape J E]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasColimitsOfShape J A]

private theorem colimitPreservationInv_eq_post (G : D ⥤ E)
    [PreservesColimitsOfShape J G] (X : J ⥤ D) :
    (preservesColimitIso G X).inv = colimit.post X G := by
  apply colimit.hom_ext
  intro j
  rw [ι_preservesColimitIso_inv, colimit.ι_post]

/-- The vertical source Iso in the comparison matrix, natural in every actual
input diagram. It combines only the two existing native comparisons. -/
def rightDerivedColimitPostcompositionIso (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] [G.PreservesHomology]
    [PreservesColimitsOfShape J G] (n : ℕ) :
    (whiskeringRight J C E).obj ((F ⋙ G).rightDerived n) ⋙ colim ≅
      (whiskeringRight J C D).obj (F.rightDerived n) ⋙ colim ⋙ G :=
  isoWhiskerRight ((whiskeringRight J C E).mapIso (F.rightDerivedCompIso G n)) colim ≪≫
    isoWhiskerLeft ((whiskeringRight J C D).obj (F.rightDerived n))
      (NatIso.ofComponents (fun X => (preservesColimitIso G X).symm) (by
        intro X Y σ
        change colim.map (whiskerRight σ G) ≫ (preservesColimitIso G Y).inv =
          (preservesColimitIso G X).inv ≫ G.map (colim.map σ)
        rw [colimitPreservationInv_eq_post, colimitPreservationInv_eq_post]
        exact (colimit.map_post σ G).symm))

/-- Every original colimit injection retains the ordinary comparison at its
original source object, followed by G of that same injection. -/
@[reassoc]
theorem rightDerivedColimitPostcompositionIso_ι (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] [G.PreservesHomology]
    [PreservesColimitsOfShape J G] (n : ℕ) (X : J ⥤ C) (j : J) :
    colimit.ι (X ⋙ (F ⋙ G).rightDerived n) j ≫
        (rightDerivedColimitPostcompositionIso F G n).hom.app X =
      (F.rightDerivedCompIso G n).hom.app (X.obj j) ≫
        G.map (colimit.ι (X ⋙ F.rightDerived n) j) := by
  change colimit.ι _ j ≫
    (colim.map (whiskerLeft X (F.rightDerivedCompIso G n).hom) ≫
      (preservesColimitIso G (X ⋙ F.rightDerived n)).inv) = _
  rw [← Category.assoc, colimit.ι_map, Category.assoc, ι_preservesColimitIso_inv]

/-- The actual comparison matrix commutes for arbitrary additive F. Neither
horizontal canonical derived-colimit comparison is assumed to be an Iso. -/
@[reassoc]
theorem rightDerivedColimitComparison_postcomposition (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] [G.PreservesHomology]
    [PreservesColimitsOfShape J G] (n : ℕ) :
    rightDerivedColimitComparison (F ⋙ G) n ≫
        whiskerLeft colim (F.rightDerivedCompIso G n).hom =
      (rightDerivedColimitPostcompositionIso F G n).hom ≫
        whiskerRight (rightDerivedColimitComparison F n) G := by
  apply NatTrans.ext
  funext X
  apply colimit.hom_ext
  intro j
  calc
    _ = (F.rightDerivedCompIso G n).hom.app (X.obj j) ≫
        G.map ((F.rightDerived n).map (colimit.ι X j)) := by
      rw [← Category.assoc, rightDerivedColimitComparison_ι]
      exact (F.rightDerivedCompIso G n).hom.naturality (colimit.ι X j)
    _ = _ := by
      rw [← Category.assoc, rightDerivedColimitPostcompositionIso_ι,
        Category.assoc, ← G.map_comp, rightDerivedColimitComparison_ι]

/-- The same source Iso is natural in any transformation of
homology-preserving J-colimit-preserving target functors. -/
@[reassoc]
theorem rightDerivedColimitPostcompositionIso_target_naturality
    (F : C ⥤ D) [F.Additive] (G H : D ⥤ E)
    [G.Additive] [H.Additive] [G.PreservesHomology] [H.PreservesHomology]
    [PreservesColimitsOfShape J G] [PreservesColimitsOfShape J H]
    (β : G ⟶ H) (n : ℕ) :
    whiskerRight ((whiskeringRight J C E).map
        (NatTrans.rightDerived (whiskerLeft F β) n)) colim ≫
        (rightDerivedColimitPostcompositionIso F H n).hom =
      (rightDerivedColimitPostcompositionIso F G n).hom ≫
        whiskerLeft ((whiskeringRight J C D).obj (F.rightDerived n) ⋙ colim) β := by
  apply NatTrans.ext
  funext X
  apply colimit.hom_ext
  intro j
  calc
    _ = (((NatTrans.rightDerived (whiskerLeft F β) n).app (X.obj j)) ≫
        (F.rightDerivedCompIso H n).hom.app (X.obj j)) ≫
        H.map (colimit.ι (X ⋙ F.rightDerived n) j) := by
      rw [← Category.assoc, colimit.ι_map, Category.assoc,
        rightDerivedColimitPostcompositionIso_ι, ← Category.assoc]
    _ = ((F.rightDerivedCompIso G n).hom.app (X.obj j) ≫
        G.map (colimit.ι (X ⋙ F.rightDerived n) j)) ≫
        β.app (colimit (X ⋙ F.rightDerived n)) := by
      rw [rightDerivedCompIso_hom_naturality_target_app, Category.assoc,
        ← β.naturality (colimit.ι (X ⋙ F.rightDerived n) j), ← Category.assoc]
    _ = _ := by rw [← rightDerivedColimitPostcompositionIso_ι, Category.assoc]

/-- Two exact targets give the actual two-step comparison matrix, preserving
the original canonical horizontal arrow and both ordinary derived comparisons. -/
@[reassoc]
theorem rightDerivedColimitComparison_two_targets
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [G.PreservesHomology]
    [PreservesColimitsOfShape J G] (H : E ⥤ A) [H.Additive] [H.PreservesHomology]
    [PreservesColimitsOfShape J H] (n : ℕ) (X : J ⥤ C) :
    ((rightDerivedColimitComparison ((F ⋙ G) ⋙ H) n).app X ≫
        ((F ⋙ G).rightDerivedCompIso H n).hom.app (colimit X)) ≫
        H.map ((F.rightDerivedCompIso G n).hom.app (colimit X)) =
      ((rightDerivedColimitPostcompositionIso (F ⋙ G) H n).hom.app X ≫
        H.map ((rightDerivedColimitPostcompositionIso F G n).hom.app X)) ≫
        H.map (G.map ((rightDerivedColimitComparison F n).app X)) := by
  rw [NatTrans.congr_app (rightDerivedColimitComparison_postcomposition (F ⋙ G) H n) X,
    Category.assoc, ← H.map_comp,
    NatTrans.congr_app (rightDerivedColimitComparison_postcomposition F G n) X,
    H.map_comp, ← Category.assoc]

section Connecting

variable [HasExactColimitsOfShape J C]

/-- The same matrix retains the original native connecting law on a genuine
short exact input colimit, with no derived-colimit exchange for F. -/
@[reassoc]
theorem rightDerivedColimitComparison_postcomposition_connecting
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesColimitsOfShape J G] (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    ((rightDerivedColimitComparison (F ⋙ G) q).app
        (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃) ≫
        (Functor.rightDerivedConnecting (F ⋙ G) q).app
          (ShortComplex.ShortExactSequences.colimitSequence S)) ≫
        (F.rightDerivedCompIso G (q + 1)).hom.app
          (colimit (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁)) =
      (rightDerivedColimitPostcompositionIso F G q).hom.app
          (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃) ≫
        G.map ((rightDerivedColimitComparison F q).app
          (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃) ≫
          (Functor.rightDerivedConnecting F q).app
            (ShortComplex.ShortExactSequences.colimitSequence S)) := by
  rw [Category.assoc, ← rightDerivedCompIso_hom_connecting_app]
  rw [← Category.assoc,
    NatTrans.congr_app (rightDerivedColimitComparison_postcomposition F G q)
      (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃),
    Category.assoc, ← G.map_comp]

end Connecting

end CategoryTheory.Functor
