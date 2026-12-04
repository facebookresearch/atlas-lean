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

For a ring presheaf `R`, ordinary presheaves of `R`-modules and native internal modules over its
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

/-- For an ordinary module presheaf `M` over `R`, the underlying functor
`M.presheaf ⋙ forget Ab` has native internal module structure over `RingObj.ofFunctor R`.
All group operations and the scalar action are pointwise the original operations; the action
satisfies its unit, associativity and two distributivity laws. -/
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

/-- The internalization functor on ordinary module presheaves keeps carrier
`M.presheaf ⋙ forget Ab` and the pointwise module operations. A morphism `f` has component
carrier `f.app X`. Identity and composition are retained componentwise. -/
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

/-- For an internal module `M` over the pointwise ring of `R`, its component type `M.X.obj X`
has the additive group obtained by evaluating its internal zero, addition and negation. The
internal group and commutativity laws give an ordinary additive commutative group. -/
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

/-- For an internal module over the pointwise ring of `R`, its component module has scalar
operation `r • x = γ[R,M.X].app X (r,x)`. The internal action and distributivity diagrams supply
the ordinary module laws, on the original component type and the original scalar ring. -/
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

/-- Recover an ordinary module presheaf from an internal module over the pointwise ring of `R`.
Its modules have original carriers `M.X.obj X`, evaluated group and action operations, and
semilinear restrictions with original functions `M.X.map f`, along the original ring maps
`R.map f`. Identities and compositions are inherited from `M.X`. -/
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

/-- For internal modules over the pointwise ring of `R`, an internal linear arrow `f` has
linear component maps `f.hom.app X`, commuting with every original restriction function. -/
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

/-- The component-recovery functor takes an internal module to its original component modules
and restrictions, and an internal linear arrow `f` to the linear component functions
`f.hom.app X`. Identity and composition are retained componentwise. -/
def internalToPresheaf : ModuleObjCat (R ⋙ forget RingCat) ⥤ PresheafOfModules.{w} R where
  obj := presheafOfInternal R
  map := presheafHomOfInternal R
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- For an internal module over the pointwise ring of `R`, recovery followed by internalization
is isomorphic to it through identity carrier functions in both directions. The comparison
retains zero, addition and scalar action; both composites are identities. -/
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

/-- For an ordinary `R`-module presheaf, internalization followed by recovery is isomorphic to it
through identity linear component maps in both directions, commuting with every semilinear
restriction. -/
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

/-- Internal modules over `RingObj.ofFunctor R` and ordinary module presheaves over `R` are
equivalent via component recovery and internalization. Both comparison directions have identity
carrier functions; the unit and counit are natural, inverse, and satisfy the triangle law. -/
def pointwiseEquivalence : ModuleObjCat (R ⋙ forget RingCat) ≌ PresheafOfModules.{w} R where
  functor := internalToPresheaf R
  inverse := presheafToInternal R
  unitIso := NatIso.ofComponents (pointwiseInternalIso R)
    (fun _ ↦ ModuleObjCat.hom_ext (by ext X x; rfl))
  counitIso := NatIso.ofComponents (pointwisePresheafIso R) (fun _ ↦ by ext X x; rfl)
  functor_unitIso_comp M := by ext X x; rfl

end CategoryTheory.ModuleObj
