/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedPresheafEquivalence

/-!
# Exponentials of coreduced affine presheaves

The ambient presheaf exponential of two coreduced objects is canonically the extension
of the exponential of their restrictions to reduced loci. The comparison is the
transpose of the extended evaluation, transported by the two shape-unit isomorphisms.
These are presheaf exponentials, not pointwise function spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SyntheticDifferentialGeometry.Affine

universe w

local notation "E" => extendFromReduced
local notation "L" => restrictToReduced

/-- Extension from reduced loci preserves the chosen presheaf exponentials. The native
criterion applies to this fully faithful right adjoint because restriction preserves products. -/
theorem extendFromReduced_monoidalClosed :
    MonoidalClosedFunctor (E : ReducedPresheaf.{max 1 w} ⥤ Presheaf.{max 1 w}) := by
  let := fullyFaithfulExtendFromReduced.{max 1 w}.full
  let := fullyFaithfulExtendFromReduced.{max 1 w}.faithful
  exact cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts E
    restrictExtendReducedAdjunction

/-- The canonical exponential comparison for extension from reduced loci. -/
def extendReducedExponentialIso (A B : ReducedPresheaf.{max 1 w}) :
    (E).obj ((ihom A).obj B) ≅ (ihom ((E).obj A)).obj ((E).obj B) := by
  letI := extendFromReduced_monoidalClosed.{w}
  exact asIso ((expComparison E A).app B)

/-- Uncurrying the extension comparison gives the extension of native evaluation,
precomposed with the inverse product comparison. -/
theorem extendReducedExponentialIso_uncurry (A B : ReducedPresheaf.{max 1 w}) :
    uncurry (A := (E).obj A) (X := (E).obj B) (Y := (E).obj ((ihom A).obj B))
        (extendReducedExponentialIso A B).hom =
      (prodComparisonIso E A ((ihom A).obj B)).inv ≫ (E).map ((ihom.ev A).app B) := by
  have h : (prodComparisonIso E A ((ihom A).obj B)).inv =
      inv (CartesianMonoidalCategory.prodComparison E A ((ihom A).obj B)) := by
    symm
    apply IsIso.inv_eq_of_hom_inv_id
    exact (prodComparisonIso E A ((ihom A).obj B)).hom_inv_id
  rw [h]
  exact uncurry_expComparison E A B

/-- The ambient exponential of two coreduced affine presheaves is the extension of the
exponential of their restrictions. -/
def coreducedExponentialIso (X Y : CoreducedPresheaf.{max 1 w}) :
    (E).obj ((ihom ((L).obj X.obj)).obj ((L).obj Y.obj)) ≅ (ihom X.obj).obj Y.obj :=
  extendReducedExponentialIso ((L).obj X.obj) ((L).obj Y.obj) ≪≫
    (ihom ((E).obj ((L).obj X.obj))).mapIso (fixedUnitIso Y).symm ≪≫
    (internalHom.mapIso (fixedUnitIso X).op).app Y.obj

/-- Evaluation after extending is the map obtained from evaluation on reduced stages,
using the original shape units to identify the two coreduced inputs and outputs. -/
def coreducedExtendedEvaluation (X Y : CoreducedPresheaf.{max 1 w}) :
    X.obj ⊗ (E).obj ((ihom ((L).obj X.obj)).obj ((L).obj Y.obj)) ⟶ Y.obj :=
  ((fixedUnitIso X).hom ▷ _) ≫
    (prodComparisonIso E ((L).obj X.obj) ((ihom ((L).obj X.obj)).obj ((L).obj Y.obj))).inv ≫
    (E).map ((ihom.ev ((L).obj X.obj)).app ((L).obj Y.obj)) ≫ (fixedUnitIso Y).inv

/-- The comparison satisfies the evaluation square for the actual ambient exponential. -/
theorem coreducedExponentialIso_uncurry (X Y : CoreducedPresheaf.{max 1 w}) :
    uncurry (coreducedExponentialIso X Y).hom = coreducedExtendedEvaluation X Y := by
  let Xr := (L).obj X.obj
  let Yr := (L).obj Y.obj
  let u : X.obj ≅ (E).obj Xr := fixedUnitIso X
  let v : Y.obj ≅ (E).obj Yr := fixedUnitIso Y
  change uncurry (((extendReducedExponentialIso Xr Yr).hom ≫
    (ihom ((E).obj Xr)).map v.inv) ≫ (pre u.hom).app Y.obj) = _
  rw [uncurry_pre_app, uncurry_natural_right, extendReducedExponentialIso_uncurry]
  simp only [coreducedExtendedEvaluation, Category.assoc, u, v, Xr, Yr]
  rfl

/-- The forward comparison is the native curry of extended evaluation. -/
theorem coreducedExponentialIso_hom_eq_curry (X Y : CoreducedPresheaf.{max 1 w}) :
    (coreducedExponentialIso X Y).hom = curry (coreducedExtendedEvaluation X Y) := by
  rw [← coreducedExponentialIso_uncurry, curry_uncurry]

/-- The ambient exponential remains coreduced. -/
theorem isIso_shapeUnit_exponential (X Y : CoreducedPresheaf.{max 1 w}) :
    IsIso (shapeUnit.app ((ihom X.obj).obj Y.obj)) :=
  (isIso_shapeUnit_iff_mem_essImage _).2 ⟨_, ⟨coreducedExponentialIso X Y⟩⟩

end SyntheticDifferentialGeometry.Affine
