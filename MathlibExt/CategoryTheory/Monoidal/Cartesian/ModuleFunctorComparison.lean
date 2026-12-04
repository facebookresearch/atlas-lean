/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFunctor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRestriction
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleCarrierTransport

/-!
# Comparisons of transported internal modules

For strong monoidal functors `F,G` between braided Cartesian categories and a natural transformation
`α : F ⟶ G`, the component on each transported module is semilinear along the component on its
scalar ring. Restricting scalars along that ring arrow gives a natural transformation of module
functors, with carrier `α.app M.X`. For a natural isomorphism, the comparison's forward and inverse
carriers are the original two components. Transport is additive on internal linear maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModuleObj

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]

/-- Transport along a strong monoidal `F` between braided Cartesian categories preserves sums
of internal `R`-linear maps: its carrier assignment is `f.hom ↦ F.map f.hom`. -/
instance mapModuleObj_additive (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    (F.mapModuleObj R).Additive where
  map_add := by
    intro M N f g
    apply ModuleObjCat.hom_ext
    change F.map (f.hom + g.hom) = F.map f.hom + F.map g.hom
    exact F.map_add' f.hom g.hom

/-- Between strong monoidal functors `F,G` of braided Cartesian categories, a natural
transformation `α` induces a transformation from the `F`-transport of `R`-modules to the
`G`-transport restricted along the ring component `α.app R.X`. The module component is
`α.app M.X`, with scalar equation `F(γ) ≫ α_M = (α_R ⊗ α_M) ≫ G(γ)` after tensor comparisons,
and it preserves zero and addition. Its naturality is the original carrier naturality square. -/
@[simps! app_hom]
def mapModuleObjNatTrans {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (α : F ⟶ G) (R : RingObjCat C) :
    F.mapModuleObj R ⟶ G.mapModuleObj R ⋙
      ModuleObjCat.restrictScalars ((mapRingObjNatTrans α).app R).hom where
  app M := by
    letI : RingObj (F.obj R.X) := ringObjObj F R.X
    letI : RingObj (G.obj R.X) := ringObjObj G R.X
    letI : ModuleObj (F.obj R.X) (F.obj M.X) := moduleObjObj F R M
    letI : ModuleObj (G.obj R.X) (G.obj M.X) := moduleObjObj G R M
    letI : IsRingHom (α.app R.X) := isRingHom_app α R
    letI : ModuleObj (F.obj R.X) (G.obj M.X) :=
      ModuleObj.scalarRestriction (α.app R.X) (G.obj M.X)
    let hAdd : IsAddMonHom (α.app M.X) :=
      ((mapAddMonNatTrans α).app (.mk M.X)).isAddMonHom_hom
    let hMod : IsModHom (F.obj R.X) (α.app M.X) := by
      constructor
      change (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) ≫ α.app M.X =
        (F.obj R.X ◁ α.app M.X) ≫ (α.app R.X ▷ G.obj M.X) ≫
          LaxMonoidal.μ G R.X M.X ≫ G.map γ[R.X, M.X]
      rw [Category.assoc, α.naturality, NatTrans.IsMonoidal.tensor_assoc,
        MonoidalCategory.tensorHom_def', Category.assoc]
    let hModule : IsModuleObjHom (F.obj R.X) (α.app M.X) :=
      { toIsAddMonHom := hAdd, toIsModHom := hMod }
    exact { hom := α.app M.X, isModuleObjHom := hModule }
  naturality _ _ f := by
    apply ModuleObjCat.hom_ext
    exact α.naturality f.hom

/-- For a natural isomorphism `e : F ≅ G` between strong monoidal functors of braided Cartesian
categories, the `F`-transport of `R`-modules is isomorphic to the `G`-transport restricted along
`e.hom.app R.X`. The two carrier components are `e.hom.app M.X` and `e.inv.app M.X`; both inverse
and naturality equations hold in the category of modules over the transported `F`-ring. -/
@[simps! hom_app_hom inv_app_hom]
def mapModuleObjNatIso {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (e : F ≅ G) (R : RingObjCat C) :
    F.mapModuleObj R ≅ G.mapModuleObj R ⋙
      ModuleObjCat.restrictScalars ((mapRingObjNatTrans e.hom).app R).hom :=
  NatIso.ofComponents
    (fun M ↦ ModuleObjCat.isoOfCarrier (M := (F.mapModuleObj R).obj M)
      (N := (G.mapModuleObj R ⋙
        ModuleObjCat.restrictScalars ((mapRingObjNatTrans e.hom).app R).hom).obj M)
      (e.app M.X) (linear := ((mapModuleObjNatTrans e.hom R).app M).isModuleObjHom))
    (by
      intro M N f
      apply ModuleObjCat.hom_ext
      exact e.hom.naturality f.hom)

end CategoryTheory.Functor
