/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Coreduced affine presheaves and presheaves on reduced loci

For affine real loci, restriction to reduced loci is left adjoint to extension by evaluation on
nilradical quotients. The latter is fully faithful and its essential image consists exactly of
the presheaves whose shape unit is invertible. Restriction and extension give inverse equivalences
between this full subcategory and presheaves on the reduced loci, in any value universe.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

namespace SyntheticDifferentialGeometry.Affine

universe w

/-- The opposite of the full subcategory of reduced commutative real algebras. -/
abbrev ReducedLocus := (CommAlgCat.Reduced.{0, 0} ℝ)ᵒᵖ

/-- Presheaves of types on reduced affine real loci. -/
abbrev ReducedPresheaf := ReducedLocusᵒᵖ ⥤ Type w

/-- Restriction of an affine presheaf to the full subcategory of reduced loci. -/
abbrev restrictToReduced : Presheaf.{w} ⥤ ReducedPresheaf.{w} :=
  (Functor.whiskeringLeft _ _ _).obj (CommAlgCat.reducedInclusion ℝ).op.op

/-- Extend a presheaf on reduced loci by evaluating it at the reduction of each affine locus. -/
abbrev extendFromReduced : ReducedPresheaf.{w} ⥤ Presheaf.{w} :=
  (Functor.whiskeringLeft _ _ _).obj (CommAlgCat.reductionReflector ℝ).op.op

/-- Restriction to reduced loci is left adjoint to extension by the reduction reflector,
by precomposition with the opposite of the adjunction on loci. -/
def restrictExtendReducedAdjunction : restrictToReduced.{w} ⊣ extendFromReduced.{w} :=
  (CommAlgCat.reductionAdjunction ℝ).op.op.whiskerLeft (Type w)

/-- The restriction–extension unit is the existing affine shape unit, given on sections by
application of the presheaf to the nilradical quotient map. -/
theorem restrictExtendReducedAdjunction_unit :
    restrictExtendReducedAdjunction.{w}.unit = shapeUnit.{w} := by
  ext X U x
  rfl

/-- The counit evaluates a reduced presheaf on the reduction counit, the descent of the
identity of the reduced test algebra through its nilradical quotient. -/
theorem restrictExtendReducedAdjunction_counit_app_app (P : ReducedPresheaf.{w})
    (U : ReducedLocusᵒᵖ) :
    (restrictExtendReducedAdjunction.counit.app P).app U =
      P.map (((CommAlgCat.reductionAdjunction ℝ).counit.app U.unop.unop).op.op) := by
  ext x
  rfl

instance reducedCounitApp_isIso (P : ReducedPresheaf.{w}) :
    IsIso (restrictExtendReducedAdjunction.counit.app P) := by
  have (U : ReducedLocusᵒᵖ) : IsIso ((restrictExtendReducedAdjunction.counit.app P).app U) := by
    rw [restrictExtendReducedAdjunction_counit_app_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

instance : IsIso restrictExtendReducedAdjunction.{w}.counit :=
  NatIso.isIso_of_isIso_app _

/-- Extension from reduced loci is fully faithful, since the restriction–extension counit
is invertible. -/
def fullyFaithfulExtendFromReduced : extendFromReduced.{w}.FullyFaithful :=
  restrictExtendReducedAdjunction.fullyFaithfulROfIsIsoCounit

/-- An affine presheaf has invertible shape unit exactly when it is isomorphic to the
extension of a presheaf on reduced affine loci. -/
theorem isIso_shapeUnit_iff_mem_essImage (P : Presheaf.{w}) :
    IsIso (shapeUnit.app P) ↔ extendFromReduced.essImage P := by
  let := fullyFaithfulExtendFromReduced.{w}.full
  let := fullyFaithfulExtendFromReduced.{w}.faithful
  rw [← restrictExtendReducedAdjunction_unit]
  exact restrictExtendReducedAdjunction.isIso_unit_app_iff_mem_essImage

/-- Restriction from coreduced affine presheaves to presheaves on reduced loci. -/
abbrev restrictCoreduced : CoreducedPresheaf.{w} ⥤ ReducedPresheaf.{w} :=
  shapeMonad.fixedPointInclusion ⋙ restrictToReduced

/-- Extension from reduced loci, with its coreduced witness. -/
def extendCoreduced : ReducedPresheaf.{w} ⥤ CoreducedPresheaf.{w} :=
  ObjectProperty.lift _ extendFromReduced fun P ↦
    (isIso_shapeUnit_iff_mem_essImage _).2 ⟨P, ⟨Iso.refl _⟩⟩

/-- Coreduced affine presheaves are equivalent to presheaves on reduced loci by literal
restriction and extension. The unit is the shape unit on coreduced objects, and the
counit is the reduction counit applied by the reduced presheaf. -/
def coreducedPresheafEquivalence : CoreducedPresheaf.{w} ≌ ReducedPresheaf.{w} where
  functor := restrictCoreduced
  inverse := extendCoreduced
  unitIso := NatIso.ofComponents
    (fun P ↦ ObjectProperty.isoMk _ (fixedUnitIso P)) (by
      intro P Q f
      apply ObjectProperty.hom_ext
      exact shapeUnit.naturality f.hom)
  counitIso := NatIso.ofComponents
    (fun P ↦ @asIso ReducedPresheaf.{w} _ _ _ (restrictExtendReducedAdjunction.counit.app P)
      (reducedCounitApp_isIso P)) (fun f ↦ restrictExtendReducedAdjunction.counit.naturality f)
  functor_unitIso_comp P := by
    have h := restrictExtendReducedAdjunction.left_triangle_components P.obj
    rw [restrictExtendReducedAdjunction_unit] at h
    exact h

/-- The equivalence unit at a coreduced presheaf has underlying map `shapeUnit.app P.obj`. -/
theorem coreducedPresheafEquivalence_unit_hom (P : CoreducedPresheaf.{w}) :
    (coreducedPresheafEquivalence.unitIso.hom.app P).hom = shapeUnit.app P.obj := rfl

/-- The equivalence counit at a reduced presheaf has section maps given by the
reduction adjunction's counit at each reduced test algebra. -/
theorem coreducedPresheafEquivalence_counit_hom_app (P : ReducedPresheaf.{w})
    (U : ReducedLocusᵒᵖ) :
    (coreducedPresheafEquivalence.counitIso.hom.app P).app U =
      P.map (((CommAlgCat.reductionAdjunction ℝ).counit.app U.unop.unop).op.op) :=
  restrictExtendReducedAdjunction_counit_app_app P U

end SyntheticDifferentialGeometry.Affine
