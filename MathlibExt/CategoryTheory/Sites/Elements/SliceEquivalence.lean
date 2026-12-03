/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Comma.Presheaf.ElementsSlice
public import MathlibExt.CategoryTheory.Sites.Elements.Topology

/-!
# Slices of a category of sheaves as sheaves on the site of elements

For a Grothendieck topology `J` on a category `C` and a sheaf `A : Sheaf J (Type w)`, with the
universes of `C` and the value universe `w` independent, this file constructs the equivalence

`Sheaf.overEquivElements A : Over A ≌ Sheaf (J.elements A.obj) (Type w)`.

Its functor sends `M : Over A` to the sheaf of fibres of `M.hom` over the elements of `A`, and its
inverse sends a sheaf `F` on the site of elements to its total sheaf `X ↦ Σ a, F(X, a)`.
It restricts the presheaf-level equivalence `Functor.Elements.overEquivPresheaf`, which holds for
every presheaf `A` with no topology.

The sheaf conditions are compared directly:

* `Functor.Elements.isSheaf_fibre_of_isSeparated`: if `A` is separated and `M.left` is a sheaf,
  the fibres of `M` form a sheaf for `J.elements A`;
* `Functor.Elements.isSheaf_of_isSheaf_fibre`: if `A` is a sheaf and the fibres of `M` form a
  sheaf, then `M.left` is a sheaf.

No sheafification, smallness condition or representability of `A` is assumed.
-/

@[expose] public section

namespace CategoryTheory

open Opposite Presieve

universe w v u

variable {C : Type u} [Category.{v} C]

namespace Functor.Elements

variable (A : Cᵒᵖ ⥤ Type w)

/-- For a presheaf `A : Cᵒᵖ ⥤ Type w`, the equivalence `Over A ≌ (A.Elementsᵒᵖᵒᵖ ⥤ Type w)`
between the slice over `A` and the presheaves on `A.Elementsᵒᵖ`. Its functor sends `M` to the
presheaf `unopUnop _ ⋙ fibre M`, `op (op (X, a)) ↦ {x : M.left.obj X // M.hom.app X x = a}`, and
its inverse sends `F` to `(totalFunctor A).obj (opOp _ ⋙ F)`,
`X ↦ Σ a : A.obj X, F.obj (op (op (X, a)))`, over `A` by the first projection. Its unit has the
components `isoTotalFibre M` and its counit at `F` is `fibreTotalIso (opOp _ ⋙ F)` whiskered by
`unopUnop _`. -/
@[implicit_reducible]
def overEquivPresheaf : Over A ≌ (A.Elementsᵒᵖᵒᵖ ⥤ Type w) where
  functor := fibreFunctor A ⋙ (Functor.whiskeringLeft _ _ _).obj (unopUnop A.Elements)
  inverse := (Functor.whiskeringLeft _ _ _).obj (opOp A.Elements) ⋙ totalFunctor A
  unitIso := NatIso.ofComponents isoTotalFibre
    (fun φ ↦ by
      apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext X
      apply ConcreteCategory.hom_ext
      intro x
      exact (Equiv.sigmaFiberEquiv _).injective rfl)
  counitIso := (NatIso.ofComponents
    (fun F ↦ (Functor.isoWhiskerLeft (unopUnop A.Elements)
      (fibreTotalIso (opOp A.Elements ⋙ F))).symm)
    (fun τ ↦ by
      apply NatTrans.ext
      funext e
      apply ConcreteCategory.hom_ext
      intro n
      rfl)).symm
  functor_unitIso_comp M := by
    apply NatTrans.ext
    funext e
    exact NatTrans.congr_app ((overEquivalence A).functor_unit_comp M) e.unop.unop

variable {A}

/-- The presheaf `(overEquivPresheaf A).functor.obj M` is `unopUnop _ ⋙ fibre M`. -/
lemma overEquivPresheaf_functor_obj (M : Over A) :
    (overEquivPresheaf A).functor.obj M = unopUnop A.Elements ⋙ fibre M :=
  rfl

/-- The unit of `overEquivPresheaf A` at `M` is `(isoTotalFibre M).hom`. -/
lemma overEquivPresheaf_unitIso_hom_app (M : Over A) :
    (overEquivPresheaf A).unitIso.hom.app M = (isoTotalFibre M).hom :=
  rfl

/-- The inverse of the unit of `overEquivPresheaf A` at `M` is `(isoTotalFibre M).inv`. -/
lemma overEquivPresheaf_unitIso_inv_app (M : Over A) :
    (overEquivPresheaf A).unitIso.inv.app M = (isoTotalFibre M).inv :=
  rfl

/-- The counit of `overEquivPresheaf A` at `F` and `op (op e)` is the component of
`fibreTotalIso (opOp _ ⋙ F)` at `e`, and its inverse is the inverse component. -/
lemma overEquivPresheaf_counitIso_app (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w) (e : A.Elements) :
    ((overEquivPresheaf A).counitIso.hom.app F).app (op (op e)) =
        (fibreTotalIso (opOp A.Elements ⋙ F)).hom.app e ∧
      ((overEquivPresheaf A).counitIso.inv.app F).app (op (op e)) =
        (fibreTotalIso (opOp A.Elements ⋙ F)).inv.app e :=
  ⟨rfl, rfl⟩

/-- The object `(overEquivPresheaf A).inverse.obj F` over `A` is
`(totalFunctor A).obj (opOp _ ⋙ F)`. -/
lemma overEquivPresheaf_inverse_obj (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w) :
    (overEquivPresheaf A).inverse.obj F = (totalFunctor A).obj (opOp A.Elements ⋙ F) :=
  rfl

variable (J : GrothendieckTopology C)

/-- For a presheaf `A : Cᵒᵖ ⥤ Type w` that is separated for `J` and `M : Over A` whose domain
`M.left` is a sheaf for `J`, the presheaf of fibres `(overEquivPresheaf A).functor.obj M` is a sheaf
for `J.elements A`. -/
theorem isSheaf_fibre_of_isSeparated (hA : Presieve.IsSeparated J A) (M : Over A)
    (hM : Presieve.IsSheaf J M.left) :
    Presieve.IsSheaf (J.elements A) ((overEquivPresheaf A).functor.obj M) := by
  intro U S hS x hx
  have hR : Sieve.elementsEquiv U S ∈ J U.unop.obj.unop := hS
  let y : FamilyOfElements M.left (Sieve.elementsEquiv U S).arrows := fun Y f hf ↦
    (x (liftOp U f) ((Sieve.elementsEquiv_iff S f).1 hf)).1
  have hy : y.Compatible := by
    intro Z₁ Z₂ W g₁ g₂ f₁ f₂ h₁ h₂ w
    have e₁ : A.map g₁.op (A.map f₁.op U.unop.val) = A.map (g₁ ≫ f₁).op U.unop.val := by simp
    have e₂ : A.map g₂.op (A.map f₂.op U.unop.val) = A.map (g₁ ≫ f₁).op U.unop.val := by
      rw [w]
      simp
    exact congrArg Subtype.val (hx
      (homMk (x := A.elementsMk (op Z₁) (A.map f₁.op U.unop.val))
        (y := A.elementsMk (op W) (A.map (g₁ ≫ f₁).op U.unop.val)) g₁.op e₁).op
      (homMk (x := A.elementsMk (op Z₂) (A.map f₂.op U.unop.val))
        (y := A.elementsMk (op W) (A.map (g₁ ≫ f₁).op U.unop.val)) g₂.op e₂).op
      ((Sieve.elementsEquiv_iff S f₁).1 h₁) ((Sieve.elementsEquiv_iff S f₂).1 h₂)
      (Quiver.Hom.unop_inj (hom_ext (congrArg Quiver.Hom.op w))))
  obtain ⟨b, hb, hub⟩ := hM _ hR y hy
  have hproj : M.hom.app _ b = U.unop.val := by
    refine (hA _ hR).ext fun Y f hf ↦ ?_
    rw [← NatTrans.naturality_apply, hb f hf]
    exact (x (liftOp U f) _).2
  refine ⟨⟨b, hproj⟩, fun V g hg ↦ ?_, fun t ht ↦ ?_⟩
  · apply Subtype.ext
    refine (hb ((π A).leftOp.map g) ((Sieve.elementsEquiv_map_iff S g).2 hg)).trans ?_
    have h := hx (𝟙 V) (isoMk (x := A.elementsMk (op V.unop.obj.unop)
        (A.map g.unop.hom U.unop.val)) (y := V.unop) (Iso.refl _) (by simp)).op.hom hg
      ((Sieve.elementsEquiv_iff S _).1 ((Sieve.elementsEquiv_map_iff S g).2 hg))
      ((Category.id_comp g).trans (isoMk_op_comp_liftOp g).symm)
    have h' := congrArg Subtype.val h
    simp only [op_id, Functor.map_id] at h'
    exact (h'.trans (M.left.map_id_apply _ _)).symm
  · apply Subtype.ext
    exact hub t.1 fun Y f hf ↦ congrArg Subtype.val (ht (liftOp U f) _)

/-- For a sheaf `A : Cᵒᵖ ⥤ Type w` for `J` and `M : Over A` whose presheaf of fibres
`(overEquivPresheaf A).functor.obj M` is a sheaf for `J.elements A`, the domain `M.left` is a
sheaf for `J`. -/
theorem isSheaf_of_isSheaf_fibre (hA : Presieve.IsSheaf J A) (M : Over A)
    (hF : Presieve.IsSheaf (J.elements A) ((overEquivPresheaf A).functor.obj M)) :
    Presieve.IsSheaf J M.left := by
  intro Y R hR x hx
  obtain ⟨a, ha, hua⟩ := hA R hR (x.map M.hom) (hx.map M.hom)
  let U : A.Elementsᵒᵖ := op (A.elementsMk (op Y) a)
  let z : FamilyOfElements ((overEquivPresheaf A).functor.obj M)
      ((Sieve.elementsEquiv U).symm R).arrows := fun V g hg ↦
    ⟨x ((π A).leftOp.map g) hg, (ha _ hg).symm.trans g.unop.map_val⟩
  have hz : z.Compatible := fun V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    Subtype.ext (hx _ _ h₁ h₂ (congrArg (π A).leftOp.map w))
  obtain ⟨t, ht, hut⟩ := hF _ (J.elementsEquiv_symm_mem_elements U hR) z hz
  refine ⟨t.1, fun Z f hf ↦ congrArg Subtype.val (ht (liftOp U f) hf), fun b hb ↦ ?_⟩
  have hba : M.hom.app _ b = a := hua _ (hb.map M.hom)
  exact congrArg Subtype.val (hut ⟨b, hba⟩ fun V g hg ↦ Subtype.ext (hb _ hg))

/-- For a sheaf `A : Cᵒᵖ ⥤ Type w` for `J` and `M : Over A`, the presheaf of fibres
`(overEquivPresheaf A).functor.obj M` is a sheaf for `J.elements A` if and only if `M.left` is a
sheaf for `J`. -/
theorem isSheaf_fibre_iff (hA : Presieve.IsSheaf J A) (M : Over A) :
    Presieve.IsSheaf (J.elements A) ((overEquivPresheaf A).functor.obj M) ↔
      Presieve.IsSheaf J M.left :=
  ⟨isSheaf_of_isSheaf_fibre J hA M, isSheaf_fibre_of_isSeparated J hA.isSeparated M⟩

/-- For a sheaf `A : Cᵒᵖ ⥤ Type w` for `J` and a sheaf `F` for `J.elements A`, the total presheaf
`((overEquivPresheaf A).inverse.obj F).left`, `X ↦ Σ a : A.obj X, F.obj (op (op (X, a)))`, is a
sheaf for `J`. -/
theorem isSheaf_total (hA : Presieve.IsSheaf J A) (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w)
    (hF : Presieve.IsSheaf (J.elements A) F) :
    Presieve.IsSheaf J ((overEquivPresheaf A).inverse.obj F).left :=
  isSheaf_of_isSheaf_fibre J hA _
    (Presieve.isSheaf_iso _ ((overEquivPresheaf A).counitIso.app F).symm hF)

end Functor.Elements

open Functor.Elements

namespace Sheaf

variable {J : GrothendieckTopology C} (A : Sheaf J (Type w))

/-- For a sheaf `A : Sheaf J (Type w)`, the equivalence
`Over A ≌ Sheaf (J.elements A.obj) (Type w)`. Its functor sends `M` to the sheaf of fibres
`op (op (X, a)) ↦ {x : M.left.obj.obj X // M.hom.hom.app X x = a}`, and its inverse sends `F` to
the total sheaf `X ↦ Σ a : A.obj.obj X, F.obj.obj (op (op (X, a)))` over `A` by the first
projection. Its unit and counit have the underlying components of the presheaf-level equivalence
`Functor.Elements.overEquivPresheaf A.obj`. -/
@[implicit_reducible]
def overEquivElements : Over A ≌ Sheaf (J.elements A.obj) (Type w) where
  functor := ObjectProperty.lift _
    (Over.post (sheafToPresheaf J (Type w)) ⋙ (overEquivPresheaf A.obj).functor)
    (fun M ↦ (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_fibre_of_isSeparated J
      ((isSheaf_iff_isSheaf_of_type _ _).1 A.property).isSeparated _
      ((isSheaf_iff_isSheaf_of_type _ _).1 M.left.property)))
  inverse :=
    { obj F := Over.mk (Y := ⟨((overEquivPresheaf A.obj).inverse.obj F.obj).left,
          (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_total J
            ((isSheaf_iff_isSheaf_of_type _ _).1 A.property) F.obj
            ((isSheaf_iff_isSheaf_of_type _ _).1 F.property))⟩)
        (ObjectProperty.homMk ((overEquivPresheaf A.obj).inverse.obj F.obj).hom)
      map f := Over.homMk
        (ObjectProperty.homMk ((overEquivPresheaf A.obj).inverse.map f.hom).left)
        (ObjectProperty.hom_ext _ (Over.w ((overEquivPresheaf A.obj).inverse.map f.hom)))
      map_id F := by
        apply Over.OverMorphism.ext
        apply ObjectProperty.hom_ext
        exact congrArg Over.Hom.left ((overEquivPresheaf A.obj).inverse.map_id F.obj)
      map_comp f g := by
        apply Over.OverMorphism.ext
        apply ObjectProperty.hom_ext
        exact congrArg Over.Hom.left ((overEquivPresheaf A.obj).inverse.map_comp f.hom g.hom) }
  unitIso := NatIso.ofComponents
    (fun M ↦ ((fullyFaithfulSheafToPresheaf J (Type w)).over A).preimageIso
      ((overEquivPresheaf A.obj).unitIso.app ((Over.post (sheafToPresheaf J (Type w))).obj M)))
    (fun f ↦ (Over.post (X := A) (sheafToPresheaf J (Type w))).map_injective
      ((overEquivPresheaf A.obj).unitIso.hom.naturality
        ((Over.post (sheafToPresheaf J (Type w))).map f)))
  counitIso := NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ ((overEquivPresheaf A.obj).counitIso.app F.obj))
    (fun f ↦ ObjectProperty.hom_ext _ ((overEquivPresheaf A.obj).counitIso.hom.naturality f.hom))
  functor_unitIso_comp M := ObjectProperty.hom_ext _
    ((overEquivPresheaf A.obj).functor_unit_comp ((Over.post (sheafToPresheaf J (Type w))).obj M))

/-- The sheaf `(overEquivElements A).functor.obj M` has underlying presheaf the presheaf of fibres
of `(Over.post (sheafToPresheaf J (Type w))).obj M`. -/
lemma overEquivElements_functor_obj_obj (M : Over A) :
    ((overEquivElements A).functor.obj M).obj =
      (overEquivPresheaf A.obj).functor.obj ((Over.post (sheafToPresheaf J (Type w))).obj M) :=
  rfl

/-- The value of `(overEquivElements A).functor.obj M` at an element `(X, a)` of `A` is the fibre
`{x : M.left.obj.obj X // M.hom.hom.app X x = a}`. -/
lemma overEquivElements_functor_obj_obj_obj (M : Over A) (U : A.obj.Elementsᵒᵖ) :
    ((overEquivElements A).functor.obj M).obj.obj (op U) =
      {x : M.left.obj.obj U.unop.obj // M.hom.hom.app U.unop.obj x = U.unop.val} :=
  rfl

/-- The total sheaf `(overEquivElements A).inverse.obj F` has underlying presheaf
`((overEquivPresheaf A.obj).inverse.obj F.obj).left` and projection
`((overEquivPresheaf A.obj).inverse.obj F.obj).hom`. -/
lemma overEquivElements_inverse_obj (F : Sheaf (J.elements A.obj) (Type w)) :
    (sheafToPresheaf J (Type w)).obj ((overEquivElements A).inverse.obj F).left =
        ((overEquivPresheaf A.obj).inverse.obj F.obj).left ∧
      ((overEquivElements A).inverse.obj F).hom.hom =
        ((overEquivPresheaf A.obj).inverse.obj F.obj).hom :=
  ⟨rfl, rfl⟩

/-- The value at `X` of the total sheaf of `F` is `Σ a : A.obj.obj X, F.obj.obj (op (op (X, a)))`,
and its projection sends `⟨a, s⟩` to `a`. -/
lemma overEquivElements_inverse_obj_left_obj_obj (F : Sheaf (J.elements A.obj) (Type w))
    (X : Cᵒᵖ) :
    ((overEquivElements A).inverse.obj F).left.obj.obj X =
      ((a : A.obj.obj X) × F.obj.obj (op (op (A.obj.elementsMk X a)))) :=
  rfl

/-- The unit of `overEquivElements A` at `M` has underlying presheaf map the unit of
`overEquivPresheaf A.obj`, `x ↦ ⟨M.hom.hom.app X x, x, rfl⟩`. -/
lemma overEquivElements_unitIso_hom_app_left_hom (M : Over A) :
    ((overEquivElements A).unitIso.hom.app M).left.hom =
      ((overEquivPresheaf A.obj).unitIso.hom.app
        ((Over.post (sheafToPresheaf J (Type w))).obj M)).left :=
  rfl

/-- The inverse of the unit of `overEquivElements A` at `M` has underlying presheaf map the inverse
of the unit of `overEquivPresheaf A.obj`, `⟨a, x⟩ ↦ x`. -/
lemma overEquivElements_unitIso_inv_app_left_hom (M : Over A) :
    ((overEquivElements A).unitIso.inv.app M).left.hom =
      ((overEquivPresheaf A.obj).unitIso.inv.app
        ((Over.post (sheafToPresheaf J (Type w))).obj M)).left :=
  rfl

/-- The counit of `overEquivElements A` at `F` has underlying presheaf map the counit of
`overEquivPresheaf A.obj` at `F.obj`. -/
lemma overEquivElements_counitIso_app_hom (F : Sheaf (J.elements A.obj) (Type w)) :
    ((overEquivElements A).counitIso.hom.app F).hom =
        ((overEquivPresheaf A.obj).counitIso.hom.app F.obj) ∧
      ((overEquivElements A).counitIso.inv.app F).hom =
        ((overEquivPresheaf A.obj).counitIso.inv.app F.obj) :=
  ⟨rfl, rfl⟩

end Sheaf

end CategoryTheory
