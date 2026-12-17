/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ExactTargetModels
public import MathlibExt.CategoryTheory.Abelian.Injective.ZeroEdgeModels
public import MathlibExt.Algebra.Homology.ExactTargetHomologyProjection

/-!
# **Actual selected-model units under exact target transport**

Let $C,D,A$ be abelian, $P_X$ actual injective resolutions in $C$, and
$F:C\to D$, $E:D\to A$ additive, with $E$ preserving homology. The original
degree-zero model unit is the mapped augmentation-to-cycles map followed by
the native homology projection. Both maps retain their actual values under
$E$, giving $\eta_{P,FE}\,;t_{P,F,E}^0=E(\eta_{P,F})$.

This equality makes the original unit, the native right-derived model chart
and exact target transport compatible. It also retains the injective-point
isomorphism whenever the actual source object is injective. No mapped
injectivity in $D$ or $A$, exactness of $F$, or expected unit square is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uA vA

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive] (E : D ⥤ A) [E.Additive] [E.PreservesHomology]

/-- **Actual augmentation-to-cycles target square.** For the abelian
categories above, actual $I$ of $X$ and additive $F,E$, the original cycle
augmentation satisfies $\ell_{I,FE}\,;c_{FI}=E(\ell_{I,F})$ through the native
cycle comparison. The original kernel maps are retained.

Source: derived here. -/
@[reassoc]
theorem toRightDerivedZero'_exactTarget {X : C} (I : InjectiveResolution X) :
    I.toRightDerivedZero' (F ⋙ E) ≫
        ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc 0).mapCyclesIso E).hom =
      E.map (I.toRightDerivedZero' F) := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let h := (K.sc 0).leftHomologyData.map E
  letI : Mono (E.map (K.iCycles 0)) := ⟨fun _ _ => Fork.IsLimit.hom_ext h.hi⟩
  apply (cancel_mono (E.map (K.iCycles 0))).1
  have hc : ((K.sc 0).mapCyclesIso E).hom ≫ E.map (K.iCycles 0) =
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).iCycles 0 :=
    ShortComplex.mapCyclesIso_hom_iCycles (K.sc 0) E
  calc
    _ = I.toRightDerivedZero' (F ⋙ E) ≫
        (((K.sc 0).mapCyclesIso E).hom ≫ E.map (K.iCycles 0)) := Category.assoc _ _ _
    _ = I.toRightDerivedZero' (F ⋙ E) ≫
        ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).iCycles 0 := by rw [hc]
    _ = E.map (F.map (I.ι.f 0)) := I.toRightDerivedZero'_comp_iCycles (F ⋙ E)
    _ = E.map (I.toRightDerivedZero' F ≫ K.iCycles 0) := by
      rw [I.toRightDerivedZero'_comp_iCycles F]
    _ = _ := E.map_comp _ _

/-- **Actual degree-zero model-unit target square.** For the same
$C,D,A,P,F,E$ and $X$, the original native model units satisfy
$\eta_{P,FE,X}\,;t_{P,F,E,X}^0=E(\eta_{P,F,X})$.

Source: derived here. -/
@[reassoc]
theorem unitModels_exactTarget_app (X : C) :
    (unitModels P (F ⋙ E)).app X ≫ (exactTargetIso P F E 0).hom.app X =
      E.map ((unitModels P F).app X) := by
  let I := P X
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  rw [unitModels_app, unitModels_app]
  change (I.toRightDerivedZero' (F ⋙ E) ≫
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ 0) ≫
      ((K.sc 0).mapHomologyIso E).hom = E.map (I.toRightDerivedZero' F ≫ K.homologyπ 0)
  rw [Category.assoc, ShortComplex.homologyπ_comp_mapHomologyIso_hom, ← Category.assoc,
    toRightDerivedZero'_exactTarget F E I, E.map_comp]

/-- **Whole actual model-unit target square.** The original native
units satisfy $\eta_{P,FE}\,;t_{P,F,E}^0=E\eta_{P,F}$ as natural
transformations, retaining every selected source-model augmentation.

Source: derived here. -/
theorem unitModels_exactTarget :
    unitModels P (F ⋙ E) ≫ (exactTargetIso P F E 0).hom =
      Functor.whiskerRight (unitModels P F) E := by
  apply NatTrans.ext'
  funext X
  exact unitModels_exactTarget_app P F E X

/-- **Actual injective-point exact target chart.** If the actual object
$X$ is injective, the original model unit and native target chart give
$EFX\cong E(H^0(FP_X))$, with the same underlying native unit.

Source: derived here. -/
def injectivePointExactTargetIso (X : C) [Injective X] :
    (F ⋙ E).obj X ≅ E.obj ((cohomologyModels P F 0).obj X) :=
  injectivePointIso P (F ⋙ E) X ≪≫ (exactTargetIso P F E 0).app X

/-- **Original value of the injective-point target chart.** For the
same $X$, the earned chart is exactly $E$ applied to the original native
injective-point model unit.

Source: derived here. -/
theorem injectivePointExactTargetIso_hom (X : C) [Injective X] :
    (injectivePointExactTargetIso P F E X).hom = E.map (injectivePointIso P F X).hom :=
  unitModels_exactTarget_app P F E X

end CategoryTheory.InjectiveResolution.Selected
