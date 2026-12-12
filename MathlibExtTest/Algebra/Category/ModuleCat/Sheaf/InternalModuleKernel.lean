/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleKernel
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod

/-! The kernel of the first-coordinate projection restricts to a proper open in a two-point
space. The second-coordinate lift survives that restriction, while a first-coordinate section
is excluded from the kernel even on the smaller open. -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleKernelTests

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

private theorem killed : keep false ≫ keep true = 0 := by
  apply SheafOfModules.hom_ext
  ext U
  rfl

private abbrev E := ModuleObj.moduleSheafEquivalence site ringSheaf
private abbrev K := ModuleObj.internalKernel site ringSheaf (keep true)
private abbrev liftK := ModuleObj.internalKernelLift site ringSheaf (keep true) (keep false) killed
private abbrev origin : singleton := ⟨(0 : Fin 2), rfl⟩
private abbrev atOrigin : whole.unop := ⟨(0 : Fin 2), Set.mem_univ _⟩
private abbrev away : whole.unop := ⟨(1 : Fin 2), Set.mem_univ _⟩
private abbrev sample : whole.unop → ℤ × ℤ :=
  fun x ↦ (2, if @Fin.val 2 x.1 = 0 then 3 else 11)
private abbrev scalar : whole.unop → ℤ := fun _ ↦ 5
private def lifted : (kernel (keep true)).val.obj whole := liftK.hom.hom.app whole sample

/-- The literal section of the internal lift has a nonzero second coordinate, with a different
value at the point lost under restriction. -/
example : ((ModuleObj.kernelSectionEquiv site ringSheaf (keep true) whole lifted).val atOrigin
      = (0, 3)) ∧
    ((ModuleObj.kernelSectionEquiv site ringSheaf (keep true) whole lifted).val away
      = (0, 11)) := by
  unfold lifted
  rw [ModuleObj.internalKernelLift_apply site ringSheaf (keep true) (keep false) killed]
  exact ⟨rfl, rfl⟩

/-- Restriction of the actual internal scalar multiple and inclusion still reads the nonzero
surviving section. -/
example : (ModuleObj.internalKernelι site ringSheaf (keep true)).hom.hom.app onePoint
    (K.X.obj.map restriction (K.moduleObj.toModObj.smul.hom.app whole (scalar, lifted))) origin =
      (0, 15) := by
  let r : coefficients.obj.obj whole := scalar
  let scaled : (kernel (keep true)).val.obj whole :=
    K.moduleObj.toModObj.smul.hom.app whole (r, lifted)
  let t : (kernel (keep true)).val.obj onePoint := K.X.obj.map restriction scaled
  let read : pairs.val.obj onePoint → ℤ × ℤ := fun s ↦ s origin
  let i := ModuleObj.internalKernelι site ringSheaf (keep true)
  change read (i.hom.hom.app onePoint t) = _
  let e := ModuleObj.kernelSectionEquiv site ringSheaf (keep true)
  calc
    _ = read (e onePoint t).val := congrArg read
      (ModuleObj.kernelSectionEquiv_val site ringSheaf (keep true) onePoint t).symm
    _ = read (pairs.val.map restriction (e whole scaled).val) :=
      congrArg read (ModuleObj.kernelSectionEquiv_restrict site ringSheaf (keep true)
        restriction scaled)
    _ = read (pairs.val.map restriction (r • e whole lifted).val) :=
      congrArg (fun s ↦ read (pairs.val.map restriction s.val))
        (ModuleObj.kernelSectionEquiv_smul site ringSheaf (keep true) whole r lifted)
    _ = (0, 15) := by
      dsimp only [e, lifted]
      rw [ModuleObj.internalKernelLift_apply site ringSheaf (keep true) (keep false) killed]
      rfl

/-- The original section is not in the linear kernel even after that same restriction. -/
example : letI : Module (coefficients.obj.obj onePoint) (pairs.val.obj onePoint) :=
      (pairs.val.obj onePoint).isModule
    (show pairs.val.obj onePoint from (E.inverse.obj pairs).X.obj.map restriction sample) ∉
      ((keep true).val.app onePoint).hom.ker := by
  intro h
  let : Module (coefficients.obj.obj onePoint) (pairs.val.obj onePoint) :=
    (pairs.val.obj onePoint).isModule
  have hz := LinearMap.mem_ker.mp h
  have hfst := congrArg (fun s : pairs.val.obj onePoint ↦ (s origin).1) hz
  exact (by decide : (2 : ℤ) ≠ 0) hfst

private theorem killedInternal : E.inverse.map (keep false) ≫ E.inverse.map (keep true) = 0 := by
  rw [← E.inverse.map_comp, killed]
  apply ModuleObjCat.hom_ext
  apply ObjectProperty.hom_ext
  ext U s
  rfl

private def probeFork : KernelFork (E.inverse.map (keep true)) :=
  KernelFork.ofι (E.inverse.map (keep false)) killedInternal

private def forkLift : E.inverse.obj pairs ⟶ K :=
  (ModuleObj.internalKernelIsLimit site ringSheaf (keep true)).lift probeFork

private theorem forkLift_fac : forkLift ≫ ModuleObj.internalKernelι site ringSheaf (keep true) =
    E.inverse.map (keep false) :=
  (ModuleObj.internalKernelIsLimit site ringSheaf (keep true)).fac probeFork
    WalkingParallelPair.zero

/-- The limiting fork's lift yields a nonzero section, as read through its factorization and
 the section kernel inclusion. -/
example : (ModuleObj.kernelSectionEquiv site ringSheaf (keep true) whole
      (forkLift.hom.hom.app whole sample)).val atOrigin = (0, 3) := by
  let t : (kernel (keep true)).val.obj whole := forkLift.hom.hom.app whole sample
  let read : pairs.val.obj whole → ℤ × ℤ := fun s ↦ s atOrigin
  change read (ModuleObj.kernelSectionEquiv site ringSheaf (keep true) whole t).val = _
  calc
    _ = read ((ModuleObj.internalKernelι site ringSheaf (keep true)).hom.hom.app whole t) :=
      congrArg read (ModuleObj.kernelSectionEquiv_val site ringSheaf (keep true) whole t)
    _ = read ((E.inverse.map (keep false)).hom.hom.app whole sample) :=
      congrArg (fun k : E.inverse.obj pairs ⟶ E.inverse.obj pairs ↦
        read (k.hom.hom.app whole sample)) forkLift_fac
    _ = (0, 3) := rfl

/-- The actual uniqueness law compares the fork's lift with the transported native lift. -/
example : forkLift = liftK :=
  ModuleObj.internalKernelLift_unique site ringSheaf (keep true) (keep false) killed
    forkLift forkLift_fac

end InternalModuleKernelTests
