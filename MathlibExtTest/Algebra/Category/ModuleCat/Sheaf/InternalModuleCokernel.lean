/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleCokernel
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! A first-coordinate projection has a nonzero quotient even after restriction to a proper
open. The second-coordinate projection reads this quotient by the internal cokernel's descent. -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleCokernelTests

open InternalRingSheafTests

attribute [local instance] CommRingObj.ofSheaf

private abbrev coefficients := ModuleObj.underlyingRingSheaf site ringSheaf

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

private def keep (first : Bool) : pairs ⟶ pairs where
  val :=
    { app := fun U ↦ by
        letI : Module (coefficients.obj.obj U) (pairs.val.obj U) := (pairs.val.obj U).isModule
        exact ConcreteCategory.ofHom (C := ModuleCat (coefficients.obj.obj U))
          { toFun := fun (s : U.unop → ℤ × ℤ) (x : U.unop) ↦
              if first then ((s x).1, 0) else (0, (s x).2)
            map_add' _ _ := by cases first <;> rfl
            map_smul' r s := by
              let r' : U.unop → ℤ := r
              let s' : U.unop → ℤ × ℤ := s
              change (fun x ↦ if first then (r' x * (s' x).1, 0)
                  else (0, r' x * (s' x).2)) =
                (fun x ↦ (r' x * (if first then ((s' x).1, 0) else (0, (s' x).2)).1,
                  r' x * (if first then ((s' x).1, 0) else (0, (s' x).2)).2))
              cases first <;> funext x <;> simp }
      naturality _ := by cases first <;> exact ModuleCat.hom_ext rfl }

private theorem killed : keep true ≫ keep false = 0 := by
  apply SheafOfModules.hom_ext
  ext U
  rfl

private abbrev E := ModuleObj.moduleSheafEquivalence site ringSheaf
private abbrev projection := ModuleObj.internalSheafifiedCokernelπ site ringSheaf (keep true)
private abbrev original := E.inverse.obj pairs
private abbrev Q := ModuleObj.internalSheafifiedCokernel site ringSheaf (keep true)
private abbrev origin : singleton := ⟨(0 : Fin 2), rfl⟩

private theorem killedInternal : E.inverse.map (keep true) ≫ E.inverse.map (keep false) = 0 := by
  rw [← E.inverse.map_comp, killed]
  apply ModuleObjCat.hom_ext
  apply ObjectProperty.hom_ext
  ext U s
  rfl

private def secondCofork : CokernelCofork (E.inverse.map (keep true)) :=
  CokernelCofork.ofπ (E.inverse.map (keep false)) killedInternal

private def readback : Q ⟶ original :=
  (ModuleObj.internalSheafifiedCokernelIsColimit site ringSheaf (keep true)).desc secondCofork

private theorem readback_fac : projection ≫ readback = E.inverse.map (keep false) :=
  (ModuleObj.internalSheafifiedCokernelIsColimit site ringSheaf (keep true)).fac
    secondCofork WalkingParallelPair.one

private abbrev sample : whole.unop → ℤ × ℤ :=
  fun x ↦ (7, if @Fin.val 2 x.1 = 0 then 3 else 11)
private abbrev alternate : whole.unop → ℤ × ℤ := fun _ ↦ (7, 5)
private def restrictClass (s : original.X.obj.obj whole) : Q.X.obj.obj onePoint :=
  Q.X.obj.map restriction (projection.hom.hom.app whole s)

private theorem readback_restrict (s : original.X.obj.obj whole) :
    readback.hom.hom.app onePoint (restrictClass s) =
      (E.inverse.map (keep false)).hom.hom.app onePoint (original.X.obj.map restriction s) := by
  have hn := congrArg (fun k : original.X.obj.obj whole ⟶ Q.X.obj.obj onePoint ↦ k s)
    (projection.hom.hom.naturality restriction)
  unfold restrictClass
  refine (congrArg (readback.hom.hom.app onePoint) hn.symm).trans ?_
  exact congrArg (fun k : original ⟶ original ↦
    k.hom.hom.app onePoint (original.X.obj.map restriction s)) readback_fac

/-- On the proper open the internal projection sends a section to the associated-sheaf unit
of its literal linear quotient class. -/
example :
    letI : Module (coefficients.obj.obj onePoint) (pairs.val.obj onePoint) :=
      (pairs.val.obj onePoint).isModule
    let s : pairs.val.obj onePoint := pairs.val.map restriction sample
    projection.hom.hom.app onePoint s =
      (CategoryTheory.toSheafify site (cokernel (keep true).val).presheaf).app onePoint
        ((ModuleObj.presheafCokernelSectionEquiv site ringSheaf (keep true) onePoint).symm
          (((keep true).val.app onePoint).hom.range.mkQ s)) :=
  ModuleObj.internalSheafifiedCokernelπ_class site ringSheaf (keep true) onePoint
    (pairs.val.map restriction sample)

/-- The two quotient sections stay distinct on the proper open; their actual descents have
second coordinates three and five. -/
example : readback.hom.hom.app onePoint (restrictClass sample) origin = (0, 3) ∧
    readback.hom.hom.app onePoint (restrictClass alternate) origin = (0, 5) ∧
    restrictClass sample ≠ restrictClass alternate := by
  let eval : Q.X.obj.obj onePoint → ℤ × ℤ := fun x ↦ readback.hom.hom.app onePoint x origin
  have hs : eval (restrictClass sample) = (0, 3) :=
    congrArg (fun t : pairs.val.obj onePoint ↦ t origin) (readback_restrict sample)
  have ha : eval (restrictClass alternate) = (0, 5) :=
    congrArg (fun t : pairs.val.obj onePoint ↦ t origin) (readback_restrict alternate)
  refine ⟨hs, ha, fun h ↦ ?_⟩
  exact (by decide : (3 : ℤ) ≠ 5) (congrArg Prod.snd (hs.symm.trans ((congrArg eval h).trans ha)))

/-- The categorical descent agrees with the image of the ordinary sheaf-module descent. -/
example : readback =
    ModuleObj.internalSheafifiedCokernelDesc site ringSheaf (keep true) (keep false) killed :=
  ModuleObj.internalSheafifiedCokernelDesc_unique site ringSheaf (keep true) (keep false) killed
    readback readback_fac

end InternalModuleCokernelTests
