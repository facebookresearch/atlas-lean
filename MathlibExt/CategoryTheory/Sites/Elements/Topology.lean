/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Sites/Over.lean` (Mathlib):
Copyright (c) 2023 Joël Riou. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joël Riou
-/

module

public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# The site of elements of a presheaf

For a Grothendieck topology `J` on a category `C` and a presheaf `A : Cᵒᵖ ⥤ Type w`, with the
universes of `C` and the value universe `w` independent, this file defines the Grothendieck
topology `J.elements A` on the category `A.Elementsᵒᵖ`, whose objects are the elements
`a ∈ A(X)` and whose arrows `(Y, b) ⟶ (X, a)` are the arrows `f : Y ⟶ X` of `C` with
`A.map f.op a = b`.

A sieve `S` on `U` is covering exactly when its image
`Sieve.elementsEquiv U S = S.functorPushforward (Functor.Elements.π A).leftOp` covers
`U.unop.obj.unop` for `J`; `Sieve.elementsEquiv U` is an order isomorphism, inverse to the
pullback of sieves. No representability, subcanonicity, sheaf condition on `A` or relation between
the universes is assumed. For a representable `A` this topology corresponds to the topology
`J.over X` on `Over X` (see `MathlibExt.CategoryTheory.Sites.Elements.Representable`).

The projection `(Functor.Elements.π A).leftOp : A.Elementsᵒᵖ ⥤ C` and, for `p : B ⟶ A`,
`(NatTrans.mapElements p).op` are continuous and cocontinuous, so precomposition along them is
`Functor.sheafPushforwardContinuous` for sheaves with values in any category.

The sieve comparison, the topology and the lemmas on covers, continuity and cocontinuity follow
Mathlib's `Sieve.overEquiv`, `GrothendieckTopology.over` and its lemmas for `Over.forget` and
`Over.map` in `Mathlib/CategoryTheory/Sites/Over.lean`.

## References

* [Stacks Project, Lemma 7.30.3 (Tag 0791)](https://stacks.math.columbia.edu/tag/0791): for a
  sheaf `F` on a site, the site `C/F` of pairs `(U, s)` with `s ∈ F(U)`, whose coverings are the
  families whose images are coverings of `C`, and the continuity and cocontinuity of its
  projection to `C`. This file works with Grothendieck topologies and any presheaf `A`.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe t w v u

variable {C : Type u} [Category.{v} C]

section

variable {A : Cᵒᵖ ⥤ Type w}

namespace Functor.Elements

/-- For a presheaf `A : Cᵒᵖ ⥤ Type w`, an object `U` of `A.Elementsᵒᵖ` and an arrow
`f : Y ⟶ U.unop.obj.unop` of `C`, the arrow `op (A.elementsMk (op Y) (A.map f.op U.unop.val)) ⟶ U`
of `A.Elementsᵒᵖ` whose underlying arrow of `C` is `f`. -/
abbrev liftOp (U : A.Elementsᵒᵖ) {Y : C} (f : Y ⟶ U.unop.obj.unop) :
    op (A.elementsMk (op Y) (A.map f.op U.unop.val)) ⟶ U :=
  (homMk (x := U.unop) (y := A.elementsMk (op Y) (A.map f.op U.unop.val)) f.op rfl).op

/-- An arrow `g : V ⟶ U` of `A.Elementsᵒᵖ` is the composite of the isomorphism with identity
underlying arrow from `V` to the domain of `liftOp U ((π A).leftOp.map g)` and that lift. -/
lemma isoMk_op_comp_liftOp {U V : A.Elementsᵒᵖ} (g : V ⟶ U) :
    (isoMk (x := A.elementsMk (op V.unop.obj.unop) (A.map g.unop.hom U.unop.val)) (y := V.unop)
        (Iso.refl _) (by simp)).op.hom ≫
      liftOp U ((π A).leftOp.map g) = g :=
  Quiver.Hom.unop_inj (hom_ext (Category.comp_id _))

/-- An arrow `liftOp U f` of `A.Elementsᵒᵖ` is the composite of the isomorphism with identity
underlying arrow from its domain to `V` and any arrow `g : V ⟶ U` with
`(π A).leftOp.map g = f`. -/
lemma liftOp_eq_comp {U V : A.Elementsᵒᵖ} (g : V ⟶ U) :
    liftOp U ((π A).leftOp.map g) =
      (isoMk (x := A.elementsMk (op V.unop.obj.unop) (A.map g.unop.hom U.unop.val)) (y := V.unop)
        (Iso.refl _) (by simp)).op.inv ≫ g :=
  Quiver.Hom.unop_inj (hom_ext (Category.comp_id _).symm)

end Functor.Elements

open Functor.Elements

namespace Sieve

/-- For a presheaf `A : Cᵒᵖ ⥤ Type w` and `U : A.Elementsᵒᵖ`, a sieve `S` on `U` contains
`liftOp U f` for every arrow `f` of `C` in its image `S.functorPushforward (π A).leftOp`. -/
lemma mem_of_mem_functorPushforward_elements {U : A.Elementsᵒᵖ} (S : Sieve U) {Y : C}
    {f : Y ⟶ U.unop.obj.unop} (hf : S.functorPushforward (π A).leftOp f) : S (liftOp U f) := by
  obtain ⟨W, h, k, hh, rfl⟩ := hf
  have hk : A.map k.op W.unop.val = A.map (k ≫ (π A).leftOp.map h).op U.unop.val := by
    rw [← h.unop.map_val]
    simp
  have e : (homMk (x := W.unop) (y := A.elementsMk (op Y)
      (A.map (k ≫ (π A).leftOp.map h).op U.unop.val)) k.op hk).op ≫ h = liftOp U _ :=
    Quiver.Hom.unop_inj (hom_ext rfl)
  rw [← e]
  exact S.downward_closed hh _

/-- For a presheaf `A : Cᵒᵖ ⥤ Type w` and `U : A.Elementsᵒᵖ`, the order isomorphism between
sieves on `U` in `A.Elementsᵒᵖ` and sieves on `U.unop.obj.unop` in `C`. It sends `S` to
`S.functorPushforward (Functor.Elements.π A).leftOp`, and its inverse sends `R` to
`R.functorPullback (Functor.Elements.π A).leftOp`. -/
def elementsEquiv (U : A.Elementsᵒᵖ) : Sieve U ≃o Sieve U.unop.obj.unop where
  toFun S := S.functorPushforward (π A).leftOp
  invFun R := R.functorPullback (π A).leftOp
  left_inv S := by
    ext V g
    refine ⟨fun hg ↦ ?_, fun hg ↦ S.image_mem_functorPushforward _ hg⟩
    rw [← isoMk_op_comp_liftOp g]
    exact S.downward_closed (mem_of_mem_functorPushforward_elements S hg) _
  right_inv R := by
    ext Y f
    refine ⟨?_, fun hf ↦ ⟨_, liftOp U f, 𝟙 _, hf, (Category.id_comp f).symm⟩⟩
    rintro ⟨W, h, k, hh, rfl⟩
    exact R.downward_closed hh k
  map_rel_iff' {S S'} := by
    refine ⟨fun h V g hg ↦ ?_, fun h ↦ functorPushforward_monotone _ _ h⟩
    have h' := h _ (S.image_mem_functorPushforward (π A).leftOp hg)
    rw [← isoMk_op_comp_liftOp g]
    exact S'.downward_closed (mem_of_mem_functorPushforward_elements S' h') _

/-- The image `Sieve.elementsEquiv U S` of a sieve `S` on `U` is
`S.functorPushforward (π A).leftOp`. -/
lemma elementsEquiv_apply {U : A.Elementsᵒᵖ} (S : Sieve U) :
    elementsEquiv U S = S.functorPushforward (π A).leftOp :=
  rfl

/-- An arrow `f` of `C` lies in the image `elementsEquiv U S` of a sieve `S` on
`U : A.Elementsᵒᵖ` exactly when `S` contains its lift `liftOp U f`. -/
lemma elementsEquiv_iff {U : A.Elementsᵒᵖ} (S : Sieve U) {Y : C} (f : Y ⟶ U.unop.obj.unop) :
    elementsEquiv U S f ↔ S (liftOp U f) :=
  ⟨mem_of_mem_functorPushforward_elements S,
    fun hf ↦ S.image_mem_functorPushforward (π A).leftOp hf⟩

/-- The underlying arrow `(π A).leftOp.map g` of an arrow `g : V ⟶ U` of `A.Elementsᵒᵖ` lies in
`elementsEquiv U S` exactly when `g` lies in `S`. -/
lemma elementsEquiv_map_iff {U V : A.Elementsᵒᵖ} (S : Sieve U) (g : V ⟶ U) :
    elementsEquiv U S ((π A).leftOp.map g) ↔ S g := by
  rw [elementsEquiv_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← isoMk_op_comp_liftOp g]
    exact S.downward_closed h _
  · rw [liftOp_eq_comp g]
    exact S.downward_closed h _

/-- An arrow `g : V ⟶ U` of `A.Elementsᵒᵖ` lies in `(elementsEquiv U).symm R` exactly when
`(π A).leftOp.map g` lies in `R`. -/
@[simp]
lemma elementsEquiv_symm_iff {U : A.Elementsᵒᵖ} (R : Sieve U.unop.obj.unop) {V : A.Elementsᵒᵖ}
    (g : V ⟶ U) : (elementsEquiv U).symm R g ↔ R ((π A).leftOp.map g) :=
  Iff.rfl

/-- For `g : V ⟶ U` in `A.Elementsᵒᵖ`, the image of the pullback `S.pullback g` is the pullback
of the image of `S` along `(π A).leftOp.map g`. -/
lemma elementsEquiv_pullback {U V : A.Elementsᵒᵖ} (g : V ⟶ U) (S : Sieve U) :
    elementsEquiv V (S.pullback g) = (elementsEquiv U S).pullback ((π A).leftOp.map g) := by
  ext Y f
  rw [elementsEquiv_iff, pullback_apply, pullback_apply, ← elementsEquiv_map_iff]
  rfl

end Sieve

end

namespace GrothendieckTopology

open Functor.Elements

variable (J : GrothendieckTopology C) (A : Cᵒᵖ ⥤ Type w)

/-- For a Grothendieck topology `J` on `C` and a presheaf `A : Cᵒᵖ ⥤ Type w`, the Grothendieck
topology on `A.Elementsᵒᵖ` in which a sieve `S` on `U` is covering exactly when
`Sieve.elementsEquiv U S`, the sieve of arrows of `C` generated by the image of `S` under
`(Functor.Elements.π A).leftOp`, covers `U.unop.obj.unop` for `J`. -/
def elements : GrothendieckTopology A.Elementsᵒᵖ where
  sieves U := Sieve.elementsEquiv U ⁻¹' J U.unop.obj.unop
  top_mem' U := by
    rw [Set.mem_preimage, OrderIso.map_top]
    exact J.top_mem _
  pullback_stable' U V S g hS := by
    rw [Set.mem_preimage, Sieve.elementsEquiv_pullback]
    exact J.pullback_stable _ hS
  transitive' U S hS R hR := J.transitive hS _ fun Y f hf ↦ by
    have h := hR ((Sieve.elementsEquiv_iff S f).mp hf)
    rwa [Set.mem_preimage, Sieve.elementsEquiv_pullback] at h

variable {A}

/-- A sieve `S` on `U : A.Elementsᵒᵖ` covers for `J.elements A` exactly when
`Sieve.elementsEquiv U S` covers `U.unop.obj.unop` for `J`. -/
lemma mem_elements_iff {U : A.Elementsᵒᵖ} (S : Sieve U) :
    S ∈ J.elements A U ↔ Sieve.elementsEquiv U S ∈ J U.unop.obj.unop :=
  Iff.rfl

/-- The pullback `(Sieve.elementsEquiv U).symm R` of a `J`-covering sieve `R` on
`U.unop.obj.unop` covers `U` for `J.elements A`. -/
lemma elementsEquiv_symm_mem_elements (U : A.Elementsᵒᵖ) {R : Sieve U.unop.obj.unop}
    (hR : R ∈ J U.unop.obj.unop) : (Sieve.elementsEquiv U).symm R ∈ J.elements A U := by
  rwa [mem_elements_iff, OrderIso.apply_symm_apply]

variable (A) in
/-- The projection `(Functor.Elements.π A).leftOp : A.Elementsᵒᵖ ⥤ C` sends covering sieves of
`J.elements A` to covering sieves of `J`. -/
lemma elements_π_coverPreserving :
    CoverPreserving (J.elements A) J (Functor.Elements.π A).leftOp where
  cover_preserve hS := hS

variable (A) in
/-- The projection `(Functor.Elements.π A).leftOp : A.Elementsᵒᵖ ⥤ C` is compatible-preserving for
`J`, for sheaves of types in any universe `t`: for a sheaf `F` for `J` and a compatible family `x`
of sections of `(π A).leftOp.op ⋙ F.obj` on a presieve `T` of `A.Elementsᵒᵖ`, arrows `g₁, g₂` in
`T` and arrows `f₁, f₂` of `C` with `f₁ ≫ (π A).leftOp.map g₁ = f₂ ≫ (π A).leftOp.map g₂`, the
restrictions of `x g₁` along `f₁` and of `x g₂` along `f₂` agree. -/
lemma elements_π_compatiblePreserving :
    CompatiblePreserving.{t} J (Functor.Elements.π A).leftOp where
  compatible {F Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ h} := by
    have e₁ : A.map f₁.op Y₁.unop.val =
        A.map (f₁ ≫ (Functor.Elements.π A).leftOp.map g₁).op Z.unop.val := by
      rw [← g₁.unop.map_val]
      simp
    have e₂ : A.map f₂.op Y₂.unop.val =
        A.map (f₁ ≫ (Functor.Elements.π A).leftOp.map g₁).op Z.unop.val := by
      rw [h, ← g₂.unop.map_val]
      simp
    exact hx (homMk (x := Y₁.unop) (y := A.elementsMk (op X)
        (A.map (f₁ ≫ (Functor.Elements.π A).leftOp.map g₁).op Z.unop.val)) f₁.op e₁).op
      (homMk (x := Y₂.unop) (y := A.elementsMk (op X)
        (A.map (f₁ ≫ (Functor.Elements.π A).leftOp.map g₁).op Z.unop.val)) f₂.op e₂).op
      hg₁ hg₂ (Quiver.Hom.unop_inj (hom_ext (congrArg Quiver.Hom.op h)))

instance : (Functor.Elements.π A).leftOp.IsCocontinuous (J.elements A) J where
  cover_lift hS := J.elementsEquiv_symm_mem_elements _ hS

instance : (Functor.Elements.π A).leftOp.IsContinuous (J.elements A) J :=
  Functor.isContinuous_of_coverPreserving (elements_π_compatiblePreserving J A)
    (elements_π_coverPreserving J A)

variable {B : Cᵒᵖ ⥤ Type w} (p : B ⟶ A)

/-- For `p : B ⟶ A`, the functor `(NatTrans.mapElements p).op : B.Elementsᵒᵖ ⥤ A.Elementsᵒᵖ`,
`(X, b) ↦ (X, p.app X b)`, sends covering sieves of `J.elements B` to covering sieves of
`J.elements A`. -/
lemma elements_mapElements_coverPreserving :
    CoverPreserving (J.elements B) (J.elements A) (NatTrans.mapElements p).op where
  cover_preserve {U S} hS := by
    rw [mem_elements_iff, Sieve.elementsEquiv_apply, ← Sieve.functorPushforward_comp]
    exact hS

/-- For `p : B ⟶ A`, the functor `G = (NatTrans.mapElements p).op : B.Elementsᵒᵖ ⥤ A.Elementsᵒᵖ`
is compatible-preserving for `J.elements A`, for sheaves of types in any universe `t`: for a sheaf
`F` for `J.elements A` and a compatible family `x` of sections of `G.op ⋙ F.obj` on a presieve `T`
of `B.Elementsᵒᵖ`, arrows `g₁, g₂` in `T` and arrows `f₁, f₂` of `A.Elementsᵒᵖ` with
`f₁ ≫ G.map g₁ = f₂ ≫ G.map g₂`, the restrictions of `x g₁` along `f₁` and of `x g₂` along `f₂`
agree. -/
lemma elements_mapElements_compatiblePreserving :
    CompatiblePreserving.{t} (J.elements A) (NatTrans.mapElements p).op where
  compatible {F Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ h} := by
    let k : X.unop.obj.unop ⟶ Z.unop.obj.unop :=
      (Functor.Elements.π A).leftOp.map (f₁ ≫ (NatTrans.mapElements p).op.map g₁)
    have hk : (Functor.Elements.π A).leftOp.map (f₂ ≫ (NatTrans.mapElements p).op.map g₂) = k :=
      congrArg (Functor.Elements.π A).leftOp.map h.symm
    have e₁ : B.map (f₁.unop.hom) Y₁.unop.val = B.map k.op Z.unop.val := by
      rw [← g₁.unop.map_val]
      simp [k]
    have e₂ : B.map (f₂.unop.hom) Y₂.unop.val = B.map k.op Z.unop.val := by
      rw [← hk, ← g₂.unop.map_val]
      simp
    let W : B.Elementsᵒᵖ := op (B.elementsMk X.unop.obj (B.map k.op Z.unop.val))
    let g₁' : W ⟶ Y₁ := (homMk (x := Y₁.unop) (y := W.unop) f₁.unop.hom e₁).op
    let g₂' : W ⟶ Y₂ := (homMk (x := Y₂.unop) (y := W.unop) f₂.unop.hom e₂).op
    have hW : p.app X.unop.obj (B.map k.op Z.unop.val) = X.unop.val := by
      rw [NatTrans.naturality_apply]
      exact (f₁ ≫ (NatTrans.mapElements p).op.map g₁).unop.map_val
    let iso : (NatTrans.mapElements p).op.obj W ≅ X :=
      (isoMk (x := X.unop) (y := ((NatTrans.mapElements p).obj W.unop)) (Iso.refl _)
        ((A.map_id_apply _ _).trans hW.symm)).op
    have h₁ : iso.inv ≫ (NatTrans.mapElements p).op.map g₁' = f₁ :=
      Quiver.Hom.unop_inj (hom_ext (Category.comp_id _))
    have h₂ : iso.inv ≫ (NatTrans.mapElements p).op.map g₂' = f₂ :=
      Quiver.Hom.unop_inj (hom_ext (Category.comp_id _))
    have hc := congrArg (F.obj.map iso.inv.op) (hx g₁' g₂' hg₁ hg₂
      (Quiver.Hom.unop_inj (hom_ext (congrArg (fun q ↦ q.unop.hom) h))))
    simp only [← h₁, ← h₂, op_comp, Functor.map_comp_apply]
    exact hc

instance : (NatTrans.mapElements p).op.IsContinuous (J.elements B) (J.elements A) :=
  Functor.isContinuous_of_coverPreserving (elements_mapElements_compatiblePreserving J p)
    (elements_mapElements_coverPreserving J p)

instance : (NatTrans.mapElements p).op.IsCocontinuous (J.elements B) (J.elements A) where
  cover_lift {U S} hS := by
    have e : Sieve.elementsEquiv U (S.functorPullback (NatTrans.mapElements p).op) =
        Sieve.elementsEquiv ((NatTrans.mapElements p).op.obj U) S := by
      ext Y f
      exact (Sieve.elementsEquiv_iff _ f).trans (Sieve.elementsEquiv_map_iff S _).symm
    rw [mem_elements_iff, e]
    exact hS

end GrothendieckTopology

end CategoryTheory
