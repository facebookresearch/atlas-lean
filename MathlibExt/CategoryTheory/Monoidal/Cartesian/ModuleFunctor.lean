/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctor
public import MathlibExt.CategoryTheory.Monoidal.Mod.Functor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module

/-!
# Transport of additive internal modules

A strong monoidal functor between braided Cartesian categories transports the native additive
group, scalar action and both distributivity laws of an internal module. The scalar ring is the
native transported ring. The braidings of Cartesian categories are the canonical swaps; no
braided-functor hypothesis, closedness or additional limits are assumed. The functor on modules
sends each linear carrier arrow to its image under the ambient functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModuleObj

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]

/-- For strong monoidal `F` between braided Cartesian categories, an internal `R`-module `M`
gives an internal module over `ringObjObj F R` on `F.obj M`. Its additive operations are the
native image additive group, and its scalar arrow is `μ[F,R,M] ≫ F.map γ[R,M]`. The action is
unital and associative and distributes over addition of vectors and of scalars. The scalar ring
need not be commutative. -/
@[reducible]
def moduleObjObj (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) (M : ModuleObjCat R.X) :
    ModuleObj (F.mapRingObj.obj R).X (F.obj M.X) := by
  letI : RingObj (F.obj R.X) := ringObjObj F R.X
  letI : AddGrpObj (F.obj M.X) := addGrpObjObj (F := F)
  letI : IsCommAddMonObj (F.obj M.X) := by
    constructor
    change (β_ (F.obj M.X) (F.obj M.X)).hom ≫ LaxMonoidal.μ F M.X M.X ≫
      F.map σ[M.X] = LaxMonoidal.μ F M.X M.X ≫ F.map σ[M.X]
    rw [← Monoidal.μ_map_braiding_assoc, ← F.map_comp, IsCommAddMonObj.add_comm]
  letI : ModObj (F.obj R.X) (F.obj M.X) := mapModObj F R.X M.X
  exact
    { toAddGrpObj := inferInstance
      toIsCommAddMonObj := inferInstance
      toModObj := mapModObj F R.X M.X
      smul_add := map_distrib_left F γ[R.X, M.X] σ[M.X] (ModuleObj.smul_add R.X M.X)
      add_smul := map_distrib_right F σ[R.X] γ[R.X, M.X] σ[M.X]
        (ModuleObj.add_smul R.X M.X) }

/-- For strong monoidal `F` between braided Cartesian categories and an internal ring
`R`, transport sends `ModuleObjCat R.X` to modules over `(F.mapRingObj.obj R).X`. Objects have
carrier `F.obj M.X`, native image addition and action `μ[F,R.X,M.X] ≫ F.map γ[R.X,M.X]`.
Linear arrows have carrier `F.map f.hom`; identities and composition are preserved. -/
@[simps, implicit_reducible]
def mapModuleObj (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    ModuleObjCat R.X ⥤ ModuleObjCat (F.mapRingObj.obj R).X where
  obj M := { X := F.obj M.X, moduleObj := moduleObjObj F R M }
  map {M N} f := by
    letI : RingObj (F.obj R.X) := ringObjObj F R.X
    letI : ModuleObj (F.obj R.X) (F.obj M.X) := moduleObjObj F R M
    letI : ModuleObj (F.obj R.X) (F.obj N.X) := moduleObjObj F R N
    let hAdd : IsAddMonHom (F.map f.hom) := inferInstance
    let hMod : IsModHom (F.obj R.X) (F.map f.hom) := mapModObj_hom F f.hom
    let hModule : IsModuleObjHom (F.obj R.X) (F.map f.hom) :=
      { toIsAddMonHom := hAdd, toIsModHom := hMod }
    exact { hom := F.map f.hom, isModuleObjHom := hModule }
  map_id M := ModuleObjCat.hom_ext (F.map_id M.X)
  map_comp f g := ModuleObjCat.hom_ext (F.map_comp f.hom g.hom)

end CategoryTheory.Functor
