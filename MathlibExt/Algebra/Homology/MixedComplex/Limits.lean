/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Limits of mixed complexes

The original native pointwise limit chain complex carries the limit of the
degree-one B maps. Projection formulas prove all mixed identities. A cone
is limiting when its degree cones are limiting; forgetting B preserves and
reflects limits of every available shape.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplex

universe v vJ u uJ

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {J : Type uJ} [Category.{vJ} J]

/-- Evaluation uses the original underlying native chain degree. -/
def evaluation (C : Type u) [Category.{v} C] [Preadditive C] (n : ℕ) :
    MixedComplex C ⥤ C := underlyingFunctor C ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) n

@[simp] theorem evaluation_obj (n : ℕ) (M : MixedComplex C) :
    (evaluation C n).obj M = M.underlying.X n := rfl

@[simp] theorem evaluation_map (n : ℕ) {M N : MixedComplex C} (f : M ⟶ N) :
    (evaluation C n).map f = f.underlying.f n := rfl

/-- A mixed cone is a limit when its actual degree cones are limits. -/
def isLimitOfEval {D : J ⥤ MixedComplex C} (c : Cone D)
    (hc : ∀ n : ℕ, IsLimit ((evaluation C n).mapCone c)) : IsLimit c := by
  let hU : IsLimit ((underlyingFunctor C).mapCone c) :=
    HomologicalComplex.isLimitOfEval (D ⋙ underlyingFunctor C) _ (fun n =>
      (hc n).ofIsoLimit
        (Functor.mapConeMapCone (H := underlyingFunctor C)
          (H' := HomologicalComplex.eval C (ComplexShape.down ℕ) n) c).symm)
  exact
    { lift := fun t =>
        { underlying := hU.lift ((underlyingFunctor C).mapCone t)
          comm_B' := fun n => by
            apply (hc (n + 1)).hom_ext
            intro j
            have hf := fun k => congrArg (fun f => f.f k)
              (hU.fac ((underlyingFunctor C).mapCone t) j)
            simp only [Functor.mapCone_π_app, underlyingFunctor_map,
              HomologicalComplex.comp_f] at hf
            simp only [Functor.mapCone_π_app, evaluation_map, Category.assoc]
            calc
              _ = (hU.lift ((underlyingFunctor C).mapCone t)).f n ≫
                  (c.π.app j).underlying.f n ≫ (D.obj j).B n := by
                rw [← (c.π.app j).comm_B]
              _ = (t.π.app j).underlying.f n ≫ (D.obj j).B n := by
                simpa only [Category.assoc] using
                  congrArg (fun f => f ≫ (D.obj j).B n) (hf n)
              _ = t.pt.B n ≫ (t.π.app j).underlying.f (n + 1) := (t.π.app j).comm_B n
              _ = _ := by rw [hf (n + 1)] }
      fac := fun t j => by
        apply MixedComplex.hom_ext
        simpa only [comp_underlying, Functor.mapCone_π_app, underlyingFunctor_map] using
          hU.fac ((underlyingFunctor C).mapCone t) j
      uniq := fun t m hm => by
        apply MixedComplex.hom_ext
        apply hU.uniq ((underlyingFunctor C).mapCone t) m.underlying
        intro j
        simpa only [comp_underlying, Functor.mapCone_π_app, underlyingFunctor_map] using
          congrArg MixedComplex.Hom.underlying (hm j) }

section Construction

variable [HasLimitsOfShape J C] (D : J ⥤ MixedComplex C)

private abbrev degreeDiagram (n : ℕ) : J ⥤ C := D ⋙ evaluation C n

private def diagramB (n : ℕ) : degreeDiagram D n ⟶ degreeDiagram D (n + 1) where
  app j := (D.obj j).B n
  naturality f := (D.map f).comm_B n

private def diagramD (n m : ℕ) : degreeDiagram D n ⟶ degreeDiagram D m where
  app j := (D.obj j).underlying.d n m
  naturality f := (D.map f).underlying.comm n m

/-- The original pointwise native limit chain complex with its induced B. -/
def limitObj : MixedComplex C where
  underlying := (HomologicalComplex.coneOfHasLimitEval (D ⋙ underlyingFunctor C)).pt
  B n := limMap (diagramB D n)
  B_sq n := by
    change limMap (diagramB D n) ≫ limMap (diagramB D (n + 1)) = 0
    apply limit.hom_ext
    intro j
    simp only [Category.assoc, limMap_π_assoc, limMap_π, diagramB, zero_comp]
    simpa only [Category.assoc, comp_zero] using
      congrArg (fun f => limit.π (degreeDiagram D n) j ≫ f) ((D.obj j).B_comp_B n)
  B_b_zero := by
    change limMap (diagramB D 0) ≫ limMap (diagramD D 1 0) = 0
    apply limit.hom_ext
    intro j
    simp only [Category.assoc, limMap_π_assoc, limMap_π, diagramB, diagramD, zero_comp]
    simpa only [Category.assoc, comp_zero] using
      congrArg (fun f => limit.π (degreeDiagram D 0) j ≫ f) (D.obj j).B_zero_comp_d
  anticomm n := by
    change limMap (diagramB D (n + 1)) ≫ limMap (diagramD D (n + 2) (n + 1)) +
      limMap (diagramD D (n + 1) n) ≫ limMap (diagramB D n) = 0
    apply limit.hom_ext
    intro j
    simp only [add_comp, Category.assoc, limMap_π_assoc, limMap_π,
      diagramB, diagramD, zero_comp]
    simpa only [comp_add, Category.assoc, comp_zero] using
      congrArg (fun f => limit.π (degreeDiagram D (n + 1)) j ≫ f) ((D.obj j).anticomm n)

/-- Every original degree projection retains the B square. -/
@[reassoc]
theorem limitObj_B_π (n : ℕ) (j : J) :
    (limitObj D).B n ≫ limit.π (D ⋙ evaluation C (n + 1)) j =
      limit.π (D ⋙ evaluation C n) j ≫ (D.obj j).B n :=
  limMap_π (diagramB D n) j

/-- The actual pointwise native projections form a cone of mixed maps. -/
def limitCone : Cone D where
  pt := limitObj D
  π :=
    { app := fun j =>
        { underlying := (HomologicalComplex.coneOfHasLimitEval (D ⋙ underlyingFunctor C)).π.app j
          comm_B' := fun n => (limitObj_B_π D n j).symm }
      naturality := fun f => by
        apply MixedComplex.hom_ext
        exact (HomologicalComplex.coneOfHasLimitEval (D ⋙ underlyingFunctor C)).π.naturality f }

/-- The induced degree cone is the original chosen limit cone. -/
def isLimitLimitConeEval (n : ℕ) : IsLimit ((evaluation C n).mapCone (limitCone D)) := by
  let e : (evaluation C n).mapCone (limitCone D) ≅ limit.cone (D ⋙ evaluation C n) :=
    Cone.ext (Iso.refl _) (fun j => by
      simp [limitCone, limitObj, evaluation, HomologicalComplex.coneOfHasLimitEval])
  exact (limit.isLimit _).ofIsoLimit e.symm

/-- All mixed identities and the universal property hold for the actual native limit. -/
def isLimitLimitCone : IsLimit (limitCone D) := isLimitOfEval _ (isLimitLimitConeEval D)

instance instHasLimit : HasLimit D := ⟨⟨⟨limitCone D, isLimitLimitCone D⟩⟩⟩

noncomputable instance instEvaluationPreservesLimit (n : ℕ) :
    PreservesLimit D (evaluation C n) :=
  preservesLimit_of_preserves_limit_cone (isLimitLimitCone D) (isLimitLimitConeEval D n)

noncomputable instance instUnderlyingPreservesLimit : PreservesLimit D (underlyingFunctor C) := by
  let e : (underlyingFunctor C).mapCone (limitCone D) ≅
      HomologicalComplex.coneOfHasLimitEval (D ⋙ underlyingFunctor C) :=
    Cone.ext (Iso.refl _) (fun j => by simp [limitCone])
  exact preservesLimit_of_preserves_limit_cone (isLimitLimitCone D)
    ((HomologicalComplex.isLimitConeOfHasLimitEval (D ⋙ underlyingFunctor C)).ofIsoLimit e.symm)

noncomputable instance instUnderlyingReflectsLimit : ReflectsLimit D (underlyingFunctor C) where
  reflects hc := ⟨isLimitOfEval _ (fun n =>
    (isLimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) n) hc).ofIsoLimit
      (Functor.mapConeMapCone (H := underlyingFunctor C)
        (H' := HomologicalComplex.eval C (ComplexShape.down ℕ) n) _))⟩

end Construction

instance instHasLimitsOfShape [HasLimitsOfShape J C] : HasLimitsOfShape J (MixedComplex C) :=
  ⟨inferInstance⟩

noncomputable instance instEvaluationPreservesLimitsOfShape [HasLimitsOfShape J C] (n : ℕ) :
    PreservesLimitsOfShape J (evaluation C n) := ⟨inferInstance⟩

noncomputable instance instUnderlyingPreservesLimitsOfShape [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (underlyingFunctor C) := ⟨inferInstance⟩

noncomputable instance instUnderlyingReflectsLimitsOfShape [HasLimitsOfShape J C] :
    ReflectsLimitsOfShape J (underlyingFunctor C) := ⟨inferInstance⟩

end MixedComplex
