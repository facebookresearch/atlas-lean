/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimodulePushforwardModels

/-!
# The normalized bar counit

A restriction morphism on bar diagonals determines a unique pushforward morphism: take the
inverse image of its closed degree-zero cochain under the enriched Hom-complex isomorphism.
The inverse is a chain map, so this cochain is again closed and defines a module morphism.

Reference: C. Brav and T. Dyckerhoff, *Relative Calabi–Yau structures*, §2.1.
-/

public noncomputable section

namespace MathlibExt.CategoryTheory.DGBimodulePushforwardModels

open _root_.CategoryTheory MathlibExt.DGSource DGModelContracts DGQuasiFunctorModels
open DGScalarExtensionModels DGBimoduleEnvelopingModels DGBarDiagonalModels DGModuleConeShiftModels

universe u
variable {k : Type u} [Field k] {A B : DGCat k} {f : A ⟶ B}
  {T : EnvelopingMap f} {R : RestrictionModel T.functor} (L : ExtensionModel T.functor R)
  {DA : EnvelopingModuleModel (diagonal A)} {DB : EnvelopingModuleModel (diagonal B)}
  {FA : FreeDiagonalSystem A} {FB : FreeDiagonalSystem B}
  {PA : BarDiagonalModel DA FA} {PB : BarDiagonalModel DB FB}
  (F : BarRestrictionMapModel f T R PA PB)

/-- The canonical bar counit, normalized by the given restriction map under enriched adjunction. -/
def barCounit : BarCounitModel L F := by
  let M : DGDerivedModules k (enveloping A A) := ⟨PA.module, PA.cofibrant⟩
  let e := L.homIso M PB.module
  let c := DGFunctor.homEquivDGCycles k _ _ F.map
  have hc := (mem_dgCycles k).mp c.property
  let t : dgCycles k (L.functor.obj M).obj PB.module := ⟨e.inv.f 0 c.val, by
    apply (mem_dgCycles k).mpr
    have h := congrArg (fun g ↦ (ModuleCat.Hom.hom g) c.val) (e.inv.comm 0 (0 + 1))
    change _ = 0
    exact h.trans ((congrArg (e.inv.f (0 + 1)).hom hc).trans (map_zero _))⟩
  let m := (DGFunctor.homEquivDGCycles k _ _).symm t
  refine ⟨m, ?_⟩
  have hm : moduleCycle m = t.val :=
    congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply t)
  rw [hm]
  exact congrArg (fun g ↦ (ModuleCat.Hom.hom (HomologicalComplex.Hom.f g 0)) c.val)
    e.inv_hom_id

/-- The enriched normalization determines the bar counit morphism uniquely. -/
theorem BarCounitModel.map_eq (C D : BarCounitModel L F) : C.map = D.map := by
  let M : DGDerivedModules k (enveloping A A) := ⟨PA.module, PA.cofibrant⟩
  let e := L.homIso M PB.module
  apply (DGFunctor.homEquivDGCycles k (L.functor.obj M).obj PB.module).injective
  apply Subtype.ext
  change moduleCycle C.map = moduleCycle D.map
  have h : (e.hom.f 0).hom (moduleCycle C.map) = (e.hom.f 0).hom (moduleCycle D.map) :=
    C.normalized.trans D.normalized.symm
  have he (x : DGHom k 0 (L.functor.obj M).obj PB.module) :
      (e.inv.f 0).hom ((e.hom.f 0).hom x) = x :=
    congrArg (fun g ↦ (ModuleCat.Hom.hom (HomologicalComplex.Hom.f g 0)) x) e.hom_inv_id
  exact (he _).symm.trans ((congrArg (e.inv.f 0).hom h).trans (he _))

end MathlibExt.CategoryTheory.DGBimodulePushforwardModels
