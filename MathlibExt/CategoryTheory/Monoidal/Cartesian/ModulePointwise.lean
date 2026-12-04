/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleCarrierTransport
public import Mathlib.Algebra.Category.ModuleCat.Presheaf

/-!
# Pointwise modules in presheaf categories

For a ring presheaf `R`, ordinary presheaves of `R`-modules and internal modules over its
pointwise internal ring have the same original component carriers and restriction maps. The two
functors below retain zero, addition, negation, scalar multiplication and all semilinear
restrictions. The unit and counit use identity component functions in both directions.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace CategoryTheory.ModuleObj

universe v u w

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})

attribute [local instance] RingObj.ofFunctor

/-- For a module presheaf `M : PresheafOfModules R`, the internal module on
`M.presheaf ⋙ forget Ab` over `RingObj.ofFunctor R` has pointwise zero, addition, negation
and scalar action from `M.obj X`. -/
@[reducible]
def ofPresheaf (M : PresheafOfModules.{w} R) :
    ModuleObj (R ⋙ forget RingCat) (M.presheaf ⋙ forget Ab) where
  zero :=
    { app X := TypeCat.ofHom (fun _ ↦ (0 : M.obj X))
      naturality _ _ f := by ext x; exact ((M.presheaf.map f).hom.map_zero).symm }
  add :=
    { app X := TypeCat.ofHom (fun x : M.obj X × M.obj X ↦ x.1 + x.2)
      naturality _ _ f := by ext x; exact ((M.presheaf.map f).hom.map_add x.1 x.2).symm }
  zero_add := by ext X x; exact zero_add (M := M.obj X) x.2
  add_zero := by ext X x; exact add_zero (M := M.obj X) x.1
  add_assoc := by ext X x; exact add_assoc (G := M.obj X) x.1.1 x.1.2 x.2
  add_comm := by ext X x; exact add_comm (G := M.obj X) x.2 x.1
  neg :=
    { app X := TypeCat.ofHom (fun x : M.obj X ↦ -x)
      naturality _ _ f := by ext x; exact ((M.presheaf.map f).hom.map_neg x).symm }
  left_neg := by ext X x; exact neg_add_cancel (G := M.obj X) x
  right_neg := by ext X x; exact add_neg_cancel (G := M.obj X) x
  smul :=
    { app X := TypeCat.ofHom (fun x : R.obj X × M.obj X ↦ x.1 • x.2)
      naturality _ _ f := by ext x; exact (M.map_smul f x.1 x.2).symm }
  one_smul := by
    ext X x
    exact one_smul (R.obj X) (show M.obj X from x.2)
  mul_smul := by
    ext X x
    exact mul_smul (show R.obj X from x.1.1) (show R.obj X from x.1.2) (show M.obj X from x.2)
  smul_add := by
    ext X x
    exact _root_.smul_add (show R.obj X from x.1) (show M.obj X from x.2.1)
      (show M.obj X from x.2.2)
  add_smul := by
    ext X x
    exact _root_.add_smul (show R.obj X from x.1.1) (show R.obj X from x.1.2)
      (show M.obj X from x.2)

/-- The functor `PresheafOfModules R ⥤ ModuleObjCat (R ⋙ forget RingCat)` has object carrier
`M.presheaf ⋙ forget Ab`, module structure `ofPresheaf R M` and morphism component function
`f.app X`. -/
@[simps! obj_X map_hom_app]
def presheafToInternal : PresheafOfModules.{w} R ⥤ ModuleObjCat (R ⋙ forget RingCat) where
  obj M := { X := M.presheaf ⋙ forget Ab, moduleObj := ofPresheaf R M }
  map {M N} f := by
    letI := ofPresheaf R M
    letI := ofPresheaf R N
    let h : M.presheaf ⋙ forget Ab ⟶ N.presheaf ⋙ forget Ab :=
      Functor.whiskerRight ((PresheafOfModules.toPresheaf R).map f) (forget Ab)
    let hModule : IsModuleObjHom (R ⋙ forget RingCat) h :=
      { toIsAddMonHom :=
          { zero_hom := by ext X x; exact (f.app X).hom.map_zero
            add_hom := by ext X x; exact (f.app X).hom.map_add x.1 x.2 }
        toIsModHom := { smul_hom := by ext X x; exact (f.app X).hom.map_smul x.1 x.2 } }
    exact { hom := h, isModuleObjHom := hModule }
  map_id M := ModuleObjCat.hom_ext (by ext X x; rfl)
  map_comp f g := ModuleObjCat.hom_ext (by ext X x; rfl)

/-- For `M : ModuleObjCat (R ⋙ forget RingCat)`, the additive commutative group on `M.X.obj X`
has zero, addition and negation obtained by evaluating the corresponding internal arrows
at `X`. -/
@[reducible]
def componentAddCommGroup (M : ModuleObjCat (R ⋙ forget RingCat)) (X : Cᵒᵖ) :
    AddCommGroup (M.X.obj X) := by
  letI : Zero (M.X.obj X) := ⟨(AddMonObj.zero (X := M.X)).app X PUnit.unit⟩
  letI : Add (M.X.obj X) := ⟨fun x y ↦ (AddMonObj.add (X := M.X)).app X (x, y)⟩
  letI : Neg (M.X.obj X) := ⟨fun x ↦ (AddGrpObj.neg (X := M.X)).app X x⟩
  letI : AddGroup (M.X.obj X) := AddGroup.ofLeftAxioms
    (fun x y z ↦ congrArg (fun f ↦ f.app X ((x, y), z)) (AddMonObj.add_assoc M.X))
    (fun x ↦ congrArg (fun f ↦ f.app X (PUnit.unit, x)) (AddMonObj.zero_add M.X))
    (fun x ↦ congrArg (fun f ↦ f.app X x) (AddGrpObj.left_neg M.X))
  exact
    { (inferInstance : AddGroup (M.X.obj X)) with
      add_comm := fun x y ↦ congrArg (fun f ↦ f.app X (y, x))
        (IsCommAddMonObj.add_comm M.X) }

attribute [local instance] componentAddCommGroup

/-- For `M : ModuleObjCat (R ⋙ forget RingCat)`, the module on `M.X.obj X` over `R.obj X` has
scalar operation `r • x = γ[R ⋙ forget RingCat,M.X].app X (r,x)` and additive structure
`componentAddCommGroup R M X`. -/
@[reducible]
def componentModule (M : ModuleObjCat (R ⋙ forget RingCat)) (X : Cᵒᵖ) :
    Module (R.obj X) (M.X.obj X) := by
  letI : SMul (R.obj X) (M.X.obj X) :=
    ⟨fun r x ↦ (ModObj.smul (M := R ⋙ forget RingCat) (X := M.X)).app X (r, x)⟩
  exact Module.ofMinimalAxioms
    (fun r x y ↦ congrArg (fun f ↦ f.app X (r, (x, y)))
      (ModuleObj.smul_add (R ⋙ forget RingCat) M.X))
    (fun r s x ↦ congrArg (fun f ↦ f.app X ((r, s), x))
      (ModuleObj.add_smul (R ⋙ forget RingCat) M.X))
    (fun r s x ↦ congrArg (fun f ↦ f.app X ((r, s), x))
      (ModObj.mul_smul (M := R ⋙ forget RingCat) M.X))
    (fun x ↦ congrArg (fun f ↦ f.app X (PUnit.unit, x))
      (ModObj.one_smul (M := R ⋙ forget RingCat) M.X))

attribute [local instance] componentModule

/-- For `M : ModuleObjCat (R ⋙ forget RingCat)`, the module presheaf over `R` has carrier
`M.X.obj X`, operations from `componentAddCommGroup R M X` and `componentModule R M X`, and
restriction function `M.X.map f` along the ring map `R.map f`. -/
def presheafOfInternal (M : ModuleObjCat (R ⋙ forget RingCat)) : PresheafOfModules.{w} R where
  obj X := ModuleCat.of (R.obj X) (M.X.obj X)
  map {_ _} f :=
    { hom' :=
      { toFun := M.X.map f
        map_add' x y :=
          (congrArg (fun h ↦ h (x, y)) ((AddMonObj.add (X := M.X)).naturality f)).symm
        map_smul' r x :=
          (congrArg (fun h ↦ h (r, x))
            ((ModObj.smul (M := R ⋙ forget RingCat) (X := M.X)).naturality f)).symm } }
  map_id X := ModuleCat.hom_ext (LinearMap.ext (fun x ↦
    congrArg (fun f ↦ f x) (M.X.map_id X)))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (fun x ↦
    congrArg (fun h ↦ h x) (M.X.map_comp f g)))

/-- For an internal module over the pointwise ring of `R`, the recovered presheaf has component
`(presheafOfInternal R M).obj X = ModuleCat.of (R.obj X) (M.X.obj X)` and restriction
`M.X.map f` on elements. -/
lemma presheafOfInternal_map_apply (M : ModuleObjCat (R ⋙ forget RingCat)) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (x : M.X.obj X) : (presheafOfInternal R M).map f x = M.X.map f x :=
  rfl

/-- For an internal linear arrow `f : M ⟶ N` over the pointwise ring of `R`, the transformation
`presheafOfInternal R M ⟶ presheafOfInternal R N` has component function `f.hom.app X`. -/
def presheafHomOfInternal {M N : ModuleObjCat (R ⋙ forget RingCat)} (f : M ⟶ N) :
    presheafOfInternal R M ⟶ presheafOfInternal R N where
  app X := ModuleCat.ofHom
    { toFun := fun x : M.X.obj X ↦ f.hom.app X x
      map_add' x y := congrArg (fun h ↦ h.app X (x, y)) (IsAddMonHom.add_hom f.hom)
      map_smul' r x := congrArg (fun h ↦ h.app X (r, x))
        (IsModHom.smul_hom (A := R ⋙ forget RingCat) (f := f.hom)) }
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun h ↦ h x) (f.hom.naturality g)

/-- The functor `ModuleObjCat (R ⋙ forget RingCat) ⥤ PresheafOfModules R` has object assignment
`M ↦ presheafOfInternal R M` and morphism assignment `f ↦ presheafHomOfInternal R f`. -/
def internalToPresheaf : ModuleObjCat (R ⋙ forget RingCat) ⥤ PresheafOfModules.{w} R where
  obj := presheafOfInternal R
  map := presheafHomOfInternal R
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- For `M : ModuleObjCat (R ⋙ forget RingCat)`, the isomorphism
`M ≅ (presheafToInternal R).obj ((internalToPresheaf R).obj M)` has identity carrier functions
in both directions. -/
def pointwiseInternalIso (M : ModuleObjCat (R ⋙ forget RingCat)) :
    M ≅ (presheafToInternal R).obj ((internalToPresheaf R).obj M) :=
  let e : M.X ≅ ((presheafToInternal R).obj ((internalToPresheaf R).obj M)).X :=
    { hom := { app X := TypeCat.ofHom (fun x ↦ x), naturality _ _ _ := rfl }
      inv := { app X := TypeCat.ofHom (fun x ↦ x), naturality _ _ _ := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  ModuleObjCat.isoOfCarrier e
    (linear :=
      { toIsAddMonHom := { zero_hom := by ext X x; rfl, add_hom := by ext X x; rfl }
        toIsModHom := { smul_hom := by ext X x; rfl } })

/-- For `M : PresheafOfModules R`, the isomorphism
`(internalToPresheaf R).obj ((presheafToInternal R).obj M) ≅ M` has identity component functions
in both directions. -/
def pointwisePresheafIso (M : PresheafOfModules.{w} R) :
    (internalToPresheaf R).obj ((presheafToInternal R).obj M) ≅ M where
  hom :=
    { app X := ModuleCat.ofHom
        { toFun := fun x ↦ x
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality _ := by ext; rfl }
  inv :=
    { app X := ModuleCat.ofHom
        { toFun := fun x ↦ x
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality _ := by ext; rfl }
  hom_inv_id := by ext X x; rfl
  inv_hom_id := by ext X x; rfl

/-- The equivalence `ModuleObjCat (R ⋙ forget RingCat) ≌ PresheafOfModules R` has functor
`internalToPresheaf R`, inverse `presheafToInternal R`, unit components `pointwiseInternalIso R`
and counit components `pointwisePresheafIso R`, with identity carrier functions. -/
def pointwiseEquivalence : ModuleObjCat (R ⋙ forget RingCat) ≌ PresheafOfModules.{w} R where
  functor := internalToPresheaf R
  inverse := presheafToInternal R
  unitIso := NatIso.ofComponents (pointwiseInternalIso R)
    (fun _ ↦ ModuleObjCat.hom_ext (by ext X x; rfl))
  counitIso := NatIso.ofComponents (pointwisePresheafIso R) (fun _ ↦ by ext X x; rfl)
  functor_unitIso_comp M := by ext X x; rfl

end CategoryTheory.ModuleObj
