/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleEquivalence
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod

/-! The sectionwise module of pairs of integer-valued functions, with coordinate swap. -/

open CategoryTheory Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleSheafTests

open InternalRingSheafTests

noncomputable section

attribute [local instance] CommRingObj.ofSheaf

private abbrev coefficients := ModuleObj.underlyingRingSheaf site ringSheaf

example : coefficients = (sheafCompose site (forget₂ CommRingCat RingCat)).obj ringSheaf :=
  ModuleObj.underlyingRingSheaf_eq_sheafCompose site ringSheaf

private abbrev pairsPresheaf : PresheafOfModules.{0} coefficients.obj where
  obj U := by
    letI : Module (coefficients.obj.obj U) (U.unop → ℤ × ℤ) := by
      change Module (U.unop → ℤ) (U.unop → ℤ × ℤ)
      infer_instance
    exact ModuleCat.of (coefficients.obj.obj U) (U.unop → ℤ × ℤ)
  map {U V} f := ConcreteCategory.ofHom (C := ModuleCat (coefficients.obj.obj U))
    { toFun := fun (s : U.unop → ℤ × ℤ) (x : V.unop) ↦ s ⟨x.1, f.unop.le x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private abbrev pairs : SheafOfModules.{0} coefficients where
  val := pairsPresheaf
  isSheaf := (Presheaf.isSheaf_iff_isSheaf_comp site _ (forget Ab)).mpr
    (TopCat.Presheaf.toType_isSheaf space (ℤ × ℤ))

private def swap : pairs ⟶ pairs where
  val :=
    { app := fun U ↦ by
        letI : Module (coefficients.obj.obj U) (pairs.val.obj U) := (pairs.val.obj U).isModule
        exact ConcreteCategory.ofHom (C := ModuleCat (coefficients.obj.obj U))
          { toFun := fun (s : U.unop → ℤ × ℤ) (x : U.unop) ↦ (s x).swap
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
      naturality _ := ModuleCat.hom_ext rfl }

private abbrev origin : singleton := ⟨(0 : Fin 2), rfl⟩
private abbrev atOrigin : whole.unop := ⟨(0 : Fin 2), Set.mem_univ _⟩
private abbrev sample : whole.unop → ℤ × ℤ := fun _ ↦ (2, 3)
private abbrev scalar : whole.unop → ℤ := fun _ ↦ 5

example : swap ≠ 𝟙 pairs := by
  intro h
  have h' := congrArg (fun f : pairs ⟶ pairs ↦ f.val.app whole sample atOrigin) h
  change ((3, 2) : ℤ × ℤ) = (2, 3) at h'
  exact (by decide : (3 : ℤ) ≠ 2) (congrArg Prod.fst h')

private abbrev E := ModuleObj.moduleSheafEquivalence site ringSheaf
private abbrev internal := E.inverse.obj pairs
private abbrev recovered := E.functor.obj internal

example (r : coefficients.obj.obj whole) (s : pairs.val.obj whole) :
    internal.moduleObj.toModObj.smul.hom.app whole (r, s) =
      (show whole.unop → ℤ from r) • (show whole.unop → ℤ × ℤ from s) := rfl

example (r : coefficients.obj.obj whole) (s : recovered.val.obj whole) :
    recovered.val.map restriction (r • s) =
      coefficients.obj.map restriction r • recovered.val.map restriction s := rfl

example : (show onePoint.unop → ℤ × ℤ from
    recovered.val.map restriction ((scalar : coefficients.obj.obj whole) •
      (sample : recovered.val.obj whole))) origin = (10, 15) := rfl

example : ((E.inverse.map swap).hom.hom.app onePoint
      (internal.X.obj.map restriction sample)) origin = (3, 2) := rfl

example : ((E.functor.map (E.inverse.map swap)).val.app onePoint
      (recovered.val.map restriction sample)) origin = (3, 2) := rfl

example : ((E.unitIso.hom.app internal).hom.hom.app onePoint
      (internal.X.obj.map restriction ((E.inverse.map swap).hom.hom.app whole sample))) origin =
    (3, 2) := rfl

example : ((E.unitIso.inv.app internal).hom.hom.app onePoint
      ((E.inverse.obj recovered).X.obj.map restriction
        ((E.inverse.map (E.functor.map (E.inverse.map swap))).hom.hom.app whole sample))) origin =
    (3, 2) := rfl

example : ((E.counitIso.hom.app pairs).val.app onePoint
      (recovered.val.map restriction
        ((E.functor.map (E.inverse.map swap)).val.app whole sample))) origin = (3, 2) := rfl

example : ((E.counitIso.inv.app pairs).val.app onePoint
      (pairs.val.map restriction (swap.val.app whole sample))) origin = (3, 2) := rfl

example : E.functor.map (E.unitIso.hom.app internal) ≫ E.counitIso.hom.app recovered =
    𝟙 recovered := E.functor_unitIso_comp internal

example : E.unitIso.hom.app internal ≫ E.inverse.map (E.counitIso.hom.app pairs) =
    𝟙 internal := E.unit_inverse_comp pairs

#print axioms CategoryTheory.ModuleObj.underlyingRingSheaf_eq_sheafCompose
#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence

end

end InternalModuleSheafTests
