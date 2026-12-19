/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleRestriction
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Ring.Prod

/-! Restriction along projection and diagonal maps on the two-point Sierpiński site. -/

open CategoryTheory Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleRestrictionTests

open InternalRingSheafTests ModuleObj

noncomputable section

attribute [local instance] CommRingObj.ofSheaf

private def pairPresheaf : (Opens space)ᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (U.unop → ℤ × ℤ)
  map {U V} f := CommRingCat.ofHom (RingHom.pi fun x : V.unop ↦
    Pi.evalRingHom (fun _ : U.unop ↦ ℤ × ℤ) ⟨x.1, f.unop.le x.2⟩)
  map_id _ := by ext s x <;> rfl
  map_comp _ _ := by ext s x <;> rfl

private def pairSheaf : Sheaf site CommRingCat :=
  ⟨pairPresheaf, (Presheaf.isSheaf_iff_isSheaf_comp site pairPresheaf (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf space (ℤ × ℤ))⟩

private def projection : pairSheaf ⟶ ringSheaf :=
  ⟨{ app := fun U ↦ CommRingCat.ofHom (RingHom.pi fun x : U.unop ↦
       (RingHom.fst ℤ ℤ).comp (Pi.evalRingHom (fun _ : U.unop ↦ ℤ × ℤ) x))
     naturality := by intros; ext s; rfl }⟩

private def diagonal : ringSheaf ⟶ pairSheaf :=
  ⟨{ app := fun U ↦ CommRingCat.ofHom (RingHom.pi fun x : U.unop ↦
       (Pi.evalRingHom (fun _ : U.unop ↦ ℤ) x).prod (Pi.evalRingHom (fun _ : U.unop ↦ ℤ) x))
     naturality := by intros; ext s; rfl }⟩

private abbrev ring : Sheaf site RingCat := underlyingRingSheaf site ringSheaf
private abbrev regular : SheafOfModules.{0} ring := SheafOfModules.unit ring
private abbrev M := (moduleSheafEquivalence site ringSheaf).inverse.obj regular
private abbrev F := restrictScalarsOfSheafHom site projection
private abbrev B :=
  SheafOfModules.restrictScalars.{0} ((underlyingRingSheafFunctor site).map projection)
private abbrev E := moduleSheafEquivalence site pairSheaf
private abbrev E' := moduleSheafEquivalence site ringSheaf
private abbrev comparison := moduleSheafEquivalence_restrictScalars site projection

private abbrev origin : singleton := ⟨(0 : Fin 2), rfl⟩
private abbrev scalars (U : (Opens space)ᵒᵖ) : U.unop → ℤ × ℤ := fun _ ↦ (5, 11)
private abbrev two (U : (Opens space)ᵒᵖ) : U.unop → ℤ := fun _ ↦ 2

example : (projection.hom.app onePoint (scalars onePoint)) origin = 5 := rfl

example : (((F.obj M).moduleObj.toModObj.smul.hom.app onePoint)
    (scalars onePoint, M.X.obj.map restriction (two whole))) origin = 10 := rfl

example (r : pairSheaf.obj.obj whole) (m : M.X.obj.obj whole) :
    (F.obj M).moduleObj.toModObj.smul.hom.app whole (r, m) =
      M.moduleObj.toModObj.smul.hom.app whole (projection.hom.app whole r, m) :=
  restrictScalarsOfSheafHom_smul_app site projection M whole r m

example : ((comparison.hom.app M).val.app onePoint
    ((E.functor.obj (F.obj M)).val.map restriction (two whole))) origin = 2 := rfl

example : ((comparison.inv.app M).val.app onePoint
    ((B.obj (E'.functor.obj M)).val.map restriction (two whole))) origin = 2 := rfl

private abbrev restricted := B.obj (E'.functor.obj M)

example : (@SMul.smul ((underlyingRingSheaf site pairSheaf).obj.obj onePoint)
    (restricted.val.obj onePoint) (restricted.val.obj onePoint).isModule.toSMul
    (scalars onePoint) (two onePoint)) origin = 10 := rfl

private abbrev inverseComparison := moduleSheafEquivalence_inverse_restrictScalars site projection

example : ((inverseComparison.hom.app regular).hom.hom.app onePoint
    ((E.inverse.obj (B.obj regular)).X.obj.map restriction (two whole))) origin = 2 := rfl

example : ((inverseComparison.inv.app regular).hom.hom.app onePoint
    ((F.obj M).X.obj.map restriction (two whole))) origin = 2 := rfl

private abbrev double : regular ⟶ regular := 𝟙 regular + 𝟙 regular
private abbrev internalDouble : M ⟶ M := E'.inverse.map double

example : (F ⋙ E.functor).map internalDouble ≫ comparison.hom.app M =
    comparison.hom.app M ≫ (E'.functor ⋙ B).map internalDouble :=
  comparison.hom.naturality internalDouble

example : ((B.map (E'.functor.map internalDouble)).val.app onePoint (two onePoint)) origin =
    4 := rfl

example : ((sheafRestrictScalarsIdIso site ringSheaf).hom.app regular).val.app whole
    (two whole) = two whole := rfl

example : (moduleSheafEquivalence_restrictScalars site (𝟙 ringSheaf)).hom.app M ≫
      (sheafRestrictScalarsIdIso site ringSheaf).hom.app (E'.functor.obj M) =
    E'.functor.map ((restrictScalarsOfSheafHomIdIso site ringSheaf).hom.app M) :=
  moduleSheafEquivalence_restrictScalars_id site ringSheaf M

private abbrev pairRing := underlyingRingSheaf site pairSheaf
private abbrev pairRegular : SheafOfModules.{0} pairRing := SheafOfModules.unit pairRing
private abbrev pairModule := E.inverse.obj pairRegular
private abbrev composite : pairSheaf ⟶ pairSheaf := projection ≫ diagonal
private abbrev Bdiag :=
  SheafOfModules.restrictScalars.{0} ((underlyingRingSheafFunctor site).map diagonal)

private abbrev compSource : SheafOfModules.{0} pairRing :=
  E.functor.obj ((restrictScalarsOfSheafHom site composite).obj pairModule)

private abbrev compTarget : SheafOfModules.{0} pairRing :=
  (Bdiag ⋙ B).obj (E.functor.obj pairModule)

private def directPath : compSource ⟶ compTarget :=
  (moduleSheafEquivalence_restrictScalars site composite).hom.app pairModule ≫
    (sheafRestrictScalarsCompIso site projection diagonal).hom.app (E.functor.obj pairModule)

private def stepwisePath : compSource ⟶ compTarget :=
  E.functor.map ((restrictScalarsOfSheafHomCompIso site projection diagonal).hom.app pairModule) ≫
    comparison.hom.app ((restrictScalarsOfSheafHom site diagonal).obj pairModule) ≫
    B.map ((moduleSheafEquivalence_restrictScalars site diagonal).hom.app pairModule)

example : directPath = stepwisePath :=
  moduleSheafEquivalence_restrictScalars_comp site projection diagonal pairModule

example : (composite.hom.app onePoint (pairSheaf.obj.map restriction (scalars whole))) origin =
    ((5, 5) : ℤ × ℤ) := rfl

private def actedAtWhole : compSource.val.obj whole :=
  @SMul.smul (pairRing.obj.obj whole) (compSource.val.obj whole)
    (compSource.val.obj whole).isModule.toSMul (scalars whole) (fun _ ↦ (2, 3))

example : (directPath.val.app onePoint (compSource.val.map restriction actedAtWhole)) origin =
    ((10, 15) : ℤ × ℤ) := rfl

example : (stepwisePath.val.app onePoint (compSource.val.map restriction actedAtWhole)) origin =
    ((10, 15) : ℤ × ℤ) := rfl

example : (stepwisePath.val.app onePoint (compSource.val.map restriction actedAtWhole)) origin ≠
    ((10, 33) : ℤ × ℤ) := by
  change ((10, 15) : ℤ × ℤ) ≠ (10, 33)
  decide

#print axioms CategoryTheory.ModuleObj.restrictScalarsOfSheafHom_smul_app
#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence_restrictScalars
#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence_inverse_restrictScalars
#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence_restrictScalars_comp

end

end InternalModuleRestrictionTests
