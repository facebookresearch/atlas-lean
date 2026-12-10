/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Limits

/-!
# Colimits of mixed complexes

The native pointwise colimit chain complex carries the colimit of the original B maps.
Coprojection formulas prove the mixed identities. All degree evaluations jointly detect colimits.
Evaluation and forgetting B preserve colimits, and forgetting B reflects them.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplex

universe v vJ u uJ

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {J : Type uJ} [Category.{vJ} J]

/-- A mixed cocone is a colimit when its actual degree cocones are colimits. -/
def isColimitOfEval {D : J ⥤ MixedComplex C} (c : Cocone D)
    (hc : ∀ n : ℕ, IsColimit ((evaluation C n).mapCocone c)) : IsColimit c := by
  let hU : IsColimit ((underlyingFunctor C).mapCocone c) :=
    HomologicalComplex.isColimitOfEval (D ⋙ underlyingFunctor C) _ (fun n =>
      (hc n).ofIsoColimit
        (Functor.mapCoconeMapCocone (H := underlyingFunctor C)
          (H' := HomologicalComplex.eval C (ComplexShape.down ℕ) n) c).symm)
  exact
    { desc := fun t =>
        { underlying := hU.desc ((underlyingFunctor C).mapCocone t)
          comm_B' := fun n => by
            apply (hc n).hom_ext
            intro j
            have hf := fun k => congrArg (fun f => f.f k)
              (hU.fac ((underlyingFunctor C).mapCocone t) j)
            simp only [Functor.mapCocone_ι_app, underlyingFunctor_map,
              HomologicalComplex.comp_f] at hf
            simp only [Functor.mapCocone_ι_app, evaluation_map]
            calc
              _ = (t.ι.app j).underlying.f n ≫ t.pt.B n := by
                simpa only [Category.assoc] using
                  congrArg (fun f => f ≫ t.pt.B n) (hf n)
              _ = (D.obj j).B n ≫ (t.ι.app j).underlying.f (n + 1) := (t.ι.app j).comm_B n
              _ = (D.obj j).B n ≫ (c.ι.app j).underlying.f (n + 1) ≫
                  (hU.desc ((underlyingFunctor C).mapCocone t)).f (n + 1) := by
                rw [hf (n + 1)]
              _ = _ := by
                simpa only [Category.assoc] using
                  congrArg (fun f => f ≫
                    (hU.desc ((underlyingFunctor C).mapCocone t)).f (n + 1))
                      ((c.ι.app j).comm_B n).symm }
      fac := fun t j => by
        apply MixedComplex.hom_ext
        simpa only [comp_underlying, Functor.mapCocone_ι_app, underlyingFunctor_map] using
          hU.fac ((underlyingFunctor C).mapCocone t) j
      uniq := fun t m hm => by
        apply MixedComplex.hom_ext
        apply hU.uniq ((underlyingFunctor C).mapCocone t) m.underlying
        intro j
        simpa only [comp_underlying, Functor.mapCocone_ι_app, underlyingFunctor_map] using
          congrArg MixedComplex.Hom.underlying (hm j) }

section Construction

variable [HasColimitsOfShape J C] (D : J ⥤ MixedComplex C)

private abbrev colimitDegreeDiagram (n : ℕ) : J ⥤ C := D ⋙ evaluation C n

private def colimitDiagramB (n : ℕ) :
    colimitDegreeDiagram D n ⟶ colimitDegreeDiagram D (n + 1) where
  app j := (D.obj j).B n
  naturality f := (D.map f).comm_B n

private def colimitDiagramD (n m : ℕ) :
    colimitDegreeDiagram D n ⟶ colimitDegreeDiagram D m where
  app j := (D.obj j).underlying.d n m
  naturality f := (D.map f).underlying.comm n m

/-- The actual native pointwise colimit chain complex with its induced B. -/
def colimitObj : MixedComplex C where
  underlying := (HomologicalComplex.coconeOfHasColimitEval (D ⋙ underlyingFunctor C)).pt
  B n := colimMap (colimitDiagramB D n)
  B_sq n := by
    change colimMap (colimitDiagramB D n) ≫ colimMap (colimitDiagramB D (n + 1)) = 0
    apply colimit.hom_ext
    intro j
    simp only [Category.assoc, ι_colimMap_assoc, ι_colimMap, colimitDiagramB, comp_zero]
    simpa only [Category.assoc, zero_comp] using
      congrArg (fun f => f ≫ colimit.ι (colimitDegreeDiagram D (n + 2)) j)
        ((D.obj j).B_comp_B n)
  B_b_zero := by
    change colimMap (colimitDiagramB D 0) ≫ colimMap (colimitDiagramD D 1 0) = 0
    apply colimit.hom_ext
    intro j
    simp only [Category.assoc, ι_colimMap_assoc, ι_colimMap, colimitDiagramB, colimitDiagramD, comp_zero]
    simpa only [Category.assoc, zero_comp] using
      congrArg (fun f => f ≫ colimit.ι (colimitDegreeDiagram D 0) j) (D.obj j).B_zero_comp_d
  anticomm n := by
    change colimMap (colimitDiagramB D (n + 1)) ≫ colimMap (colimitDiagramD D (n + 2) (n + 1)) +
      colimMap (colimitDiagramD D (n + 1) n) ≫ colimMap (colimitDiagramB D n) = 0
    apply colimit.hom_ext
    intro j
    simp only [comp_add, Category.assoc, ι_colimMap_assoc, ι_colimMap,
      colimitDiagramB, colimitDiagramD, comp_zero]
    simpa only [add_comp, Category.assoc, zero_comp] using
      congrArg (fun f => f ≫ colimit.ι (colimitDegreeDiagram D (n + 1)) j)
        ((D.obj j).anticomm n)

/-- Each original coprojection intertwines the actual induced B. -/
@[reassoc]
theorem ι_colimitObj_B (n : ℕ) (j : J) :
    colimit.ι (D ⋙ evaluation C n) j ≫ (colimitObj D).B n =
      (D.obj j).B n ≫ colimit.ι (D ⋙ evaluation C (n + 1)) j :=
  ι_colimMap (colimitDiagramB D n) j

/-- The native pointwise coprojections form a cocone of actual mixed maps. -/
def colimitCocone : Cocone D where
  pt := colimitObj D
  ι :=
    { app := fun j =>
        { underlying :=
            (HomologicalComplex.coconeOfHasColimitEval (D ⋙ underlyingFunctor C)).ι.app j
          comm_B' := fun n => ι_colimitObj_B D n j }
      naturality := fun f => by
        apply MixedComplex.hom_ext
        exact (HomologicalComplex.coconeOfHasColimitEval (D ⋙ underlyingFunctor C)).ι.naturality f }

/-- Every degree cocone is the original native chosen colimit cocone. -/
def isColimitColimitCoconeEval (n : ℕ) :
    IsColimit ((evaluation C n).mapCocone (colimitCocone D)) := by
  let e : (evaluation C n).mapCocone (colimitCocone D) ≅ colimit.cocone (D ⋙ evaluation C n) :=
    Cocone.ext (Iso.refl _) (fun j => by
      simp [colimitCocone, colimitObj, evaluation, HomologicalComplex.coconeOfHasColimitEval])
  exact (colimit.isColimit _).ofIsoColimit e.symm

/-- The induced mixed cocone has its actual universal property. -/
def isColimitColimitCocone : IsColimit (colimitCocone D) :=
  isColimitOfEval _ (isColimitColimitCoconeEval D)

instance instHasColimit : HasColimit D := ⟨⟨⟨colimitCocone D, isColimitColimitCocone D⟩⟩⟩

noncomputable instance instEvaluationPreservesColimit (n : ℕ) :
    PreservesColimit D (evaluation C n) :=
  preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone D)
    (isColimitColimitCoconeEval D n)

noncomputable instance instUnderlyingPreservesColimit : PreservesColimit D (underlyingFunctor C) := by
  let e : (underlyingFunctor C).mapCocone (colimitCocone D) ≅
      HomologicalComplex.coconeOfHasColimitEval (D ⋙ underlyingFunctor C) :=
    Cocone.ext (Iso.refl _) (fun j => by simp [colimitCocone])
  exact preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone D)
    ((HomologicalComplex.isColimitCoconeOfHasColimitEval
      (D ⋙ underlyingFunctor C)).ofIsoColimit e.symm)

noncomputable instance instUnderlyingReflectsColimit : ReflectsColimit D (underlyingFunctor C) where
  reflects hc := ⟨isColimitOfEval _ (fun n =>
    (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) n) hc).ofIsoColimit
      (Functor.mapCoconeMapCocone (H := underlyingFunctor C)
        (H' := HomologicalComplex.eval C (ComplexShape.down ℕ) n) _))⟩

end Construction

instance instHasColimitsOfShape [HasColimitsOfShape J C] : HasColimitsOfShape J (MixedComplex C) :=
  ⟨inferInstance⟩

noncomputable instance instEvaluationPreservesColimitsOfShape [HasColimitsOfShape J C] (n : ℕ) :
    PreservesColimitsOfShape J (evaluation C n) := ⟨inferInstance⟩

noncomputable instance instUnderlyingPreservesColimitsOfShape [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (underlyingFunctor C) := ⟨inferInstance⟩

noncomputable instance instUnderlyingReflectsColimitsOfShape [HasColimitsOfShape J C] :
    ReflectsColimitsOfShape J (underlyingFunctor C) := ⟨inferInstance⟩

end MixedComplex
