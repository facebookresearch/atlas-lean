/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientChange

/-!
# Commuting functor squares on Ext-image cokernels

An actual natural isomorphism `F ⋙ B ≅ A ⋙ F'` between exact additive functors
gives a map from the image cokernel of `F` to that of `F'` at the source objects
`AX, AY`. The map applies `B` to a representative and conjugates its endpoints
by the given natural isomorphism. Its image-stability proof uses the source Ext
map of `A`; no bijectivity of either functor or of the resulting cokernel map
is assumed.

These maps respect units and composition of squares. A commuting change of
squares gives equality after the actual source endpoint actions, in the honest
mixed-endpoint cokernel `Ext(F'(AX), F'(A'Y))/image`.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD uC₁ vC₁ uD₁ vD₁ uC₂ vC₂ uD₂ vD₂ eC eD eC₁ eD₁ eC₂ eD₂

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {C₁ : Type uC₁} [Category.{vC₁} C₁] [Abelian C₁] [HasExt.{eC₁} C₁]
  {D₁ : Type uD₁} [Category.{vD₁} D₁] [Abelian D₁] [HasExt.{eD₁} D₁]
  (F : C ⥤ D) (A : C ⥤ C₁) (B : D ⥤ D₁) (F₁ : C₁ ⥤ D₁)
  [F.Additive] [A.Additive] [B.Additive] [F₁.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  [PreservesFiniteLimits B] [PreservesFiniteColimits B]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  (θ : F ⋙ B ≅ A ⋙ F₁)

private def squareHom (X Y : C) (n : ℕ) :
    Ext.{eD} (F.obj X) (F.obj Y) n →+
      Ext.{eD₁} (F₁.obj (A.obj X)) (F₁.obj (A.obj Y)) n :=
  ((Ext.mk₀ (θ.hom.app Y)).postcomp (F₁.obj (A.obj X)) (add_zero n)).comp
    (((Ext.mk₀ (θ.inv.app X)).precomp (B.obj (F.obj Y)) (zero_add n)).comp
      (B.mapExtAddHom (F.obj X) (F.obj Y) n))

private theorem squareHom_source {X Y : C} {n : ℕ} (z : Ext.{eC} X Y n) :
    squareHom F A B F₁ θ X Y n (z.mapExactFunctor F) =
      (z.mapExactFunctor A).mapExactFunctor F₁ := by
  change ((Ext.mk₀ (θ.inv.app X)).comp
      ((z.mapExactFunctor F).mapExactFunctor B) (zero_add n)).comp
      (Ext.mk₀ (θ.hom.app Y)) (add_zero n) = _
  rw [Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_mapExactFunctor z F B,
    Ext.mapExactFunctor_comp_mk₀_natTransApp z θ.hom,
    Ext.mk₀_comp_mk₀_assoc, θ.inv_hom_id_app, Ext.mk₀_id_comp,
    Ext.comp_mapExactFunctor]

/-- A commuting exact functor square maps the original image into the new source image. -/
private theorem image_square (X Y : C) (n : ℕ) :
    image F X Y n ≤ (image F₁ (A.obj X) (A.obj Y) n).comap
      (squareHom F A B F₁ θ X Y n) := by
  rintro x ⟨z, rfl⟩
  refine ⟨z.mapExactFunctor A, ?_⟩
  exact (squareHom_source F A B F₁ θ z).symm

/-- The image-cokernel comparison induced by an actual commuting exact functor square. -/
def mapSquare (X Y : C) (n : ℕ) :
    Cokernel F X Y n →+ Cokernel F₁ (A.obj X) (A.obj Y) n :=
  QuotientAddGroup.map (image F X Y n) (image F₁ (A.obj X) (A.obj Y) n)
    (squareHom F A B F₁ θ X Y n) (image_square F A B F₁ θ X Y n)

@[simp]
theorem mapSquare_mk (X Y : C) (n : ℕ) (z : Ext.{eD} (F.obj X) (F.obj Y) n) :
    mapSquare F A B F₁ θ X Y n (z : Cokernel F X Y n) =
      (((Ext.mk₀ (θ.inv.app X)).comp (z.mapExactFunctor B) (zero_add n)).comp
        (Ext.mk₀ (θ.hom.app Y)) (add_zero n) :
          Cokernel F₁ (A.obj X) (A.obj Y) n) := rfl

private theorem squareHom_comp {X Y Z : C} {n d m : ℕ}
    (x : Ext.{eD} (F.obj X) (F.obj Y) n)
    (y : Ext.{eD} (F.obj Y) (F.obj Z) d) (h : n + d = m) :
    squareHom F A B F₁ θ X Z m (x.comp y h) =
      (squareHom F A B F₁ θ X Y n x).comp (squareHom F A B F₁ θ Y Z d y) h := by
  change ((Ext.mk₀ (θ.inv.app X)).comp ((x.comp y h).mapExactFunctor B)
      (zero_add m)).comp (Ext.mk₀ (θ.hom.app Z)) (add_zero m) = _
  rw [Ext.mapExactFunctor_comp]
  have hfirst := Ext.comp_assoc (Ext.mk₀ (θ.inv.app X))
    (x.mapExactFunctor B) (y.mapExactFunctor B) (zero_add n) h
      (by simpa only [zero_add] using h)
  have hmiddle :
      (((Ext.mk₀ (θ.inv.app X)).comp (x.mapExactFunctor B) (zero_add n)).comp
        (Ext.mk₀ (θ.hom.app Y)) (add_zero n)).comp
          ((Ext.mk₀ (θ.inv.app Y)).comp (y.mapExactFunctor B) (zero_add d)) h =
      ((Ext.mk₀ (θ.inv.app X)).comp (x.mapExactFunctor B) (zero_add n)).comp
        (y.mapExactFunctor B) h := by
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc,
      θ.hom_inv_id_app, Ext.mk₀_id_comp]
  rw [← hfirst]
  rw [← hmiddle, Ext.comp_assoc_of_third_deg_zero]

/-- Square comparisons intertwine right source actions through the actual source functor. -/
theorem mapSquare_postFromSource {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (mapSquare F A B F₁ θ X Z m).comp (postFromSource F γ h) =
      (postFromSource F₁ (γ.mapExactFunctor A) h).comp
        (mapSquare F A B F₁ θ X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun x => ?_)
  change (squareHom F A B F₁ θ X Z m (x.comp (γ.mapExactFunctor F) h) :
    Cokernel F₁ (A.obj X) (A.obj Z) m) = _
  rw [squareHom_comp, squareHom_source]

/-- Square comparisons intertwine left source actions through the actual source functor. -/
theorem mapSquare_preFromSource {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    (mapSquare F A B F₁ θ W Y m).comp (preFromSource F φ h) =
      (preFromSource F₁ (φ.mapExactFunctor A) h).comp
        (mapSquare F A B F₁ θ X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun x => ?_)
  change (squareHom F A B F₁ θ W Y m ((φ.mapExactFunctor F).comp x h) :
    Cokernel F₁ (A.obj W) (A.obj Y) m) = _
  rw [squareHom_comp, squareHom_source]

/-- The unit functor square is given by the two actual functor unitors. -/
def unitSquare : F ⋙ 𝟭 D ≅ 𝟭 C ⋙ F :=
  Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm

/-- The unit square acts identically on the image cokernel. -/
@[simp]
theorem mapSquare_unit (X Y : C) (n : ℕ) :
    mapSquare F (𝟭 C) (𝟭 D) F (unitSquare F) X Y n =
      AddMonoidHom.id (Cokernel F X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun x => ?_)
  rw [mapSquare_mk]
  simp only [unitSquare, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app,
    Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id,
    Ext.id_mapExactFunctor, Ext.mk₀_id_comp, Ext.comp_mk₀_id]

section Composition

variable {C₂ : Type uC₂} [Category.{vC₂} C₂] [Abelian C₂] [HasExt.{eC₂} C₂]
  {D₂ : Type uD₂} [Category.{vD₂} D₂] [Abelian D₂] [HasExt.{eD₂} D₂]
  (A₂ : C₁ ⥤ C₂) (B₂ : D₁ ⥤ D₂) (F₂ : C₂ ⥤ D₂)
  [A₂.Additive] [B₂.Additive] [F₂.Additive]
  [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
  [PreservesFiniteLimits B₂] [PreservesFiniteColimits B₂]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  (ψ : F₁ ⋙ B₂ ≅ A₂ ⋙ F₂)

/-- Compose the two given functor squares using native whiskering and association. -/
def compSquare : F ⋙ (B ⋙ B₂) ≅ (A ⋙ A₂) ⋙ F₂ :=
  (Functor.associator F B B₂).symm ≪≫ Functor.isoWhiskerRight θ B₂ ≪≫
    Functor.associator A F₁ B₂ ≪≫ Functor.isoWhiskerLeft A ψ ≪≫
      (Functor.associator A A₂ F₂).symm

private theorem compSquare_hom_app (X : C) :
    (compSquare F A B F₁ θ A₂ B₂ F₂ ψ).hom.app X =
      B₂.map (θ.hom.app X) ≫ ψ.hom.app (A.obj X) := by
  simp only [compSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, whiskerRight_app,
    whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

private theorem compSquare_inv_app (X : C) :
    (compSquare F A B F₁ θ A₂ B₂ F₂ ψ).inv.app X =
      ψ.inv.app (A.obj X) ≫ B₂.map (θ.inv.app X) := by
  simp only [compSquare, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, whiskerRight_app,
    whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

/-- The cokernel map of a composed square is the composite of the two cokernel maps. -/
theorem mapSquare_comp (X Y : C) (n : ℕ) :
    (mapSquare F₁ A₂ B₂ F₂ ψ (A.obj X) (A.obj Y) n).comp
        (mapSquare F A B F₁ θ X Y n) =
      mapSquare F (A ⋙ A₂) (B ⋙ B₂) F₂
        (compSquare F A B F₁ θ A₂ B₂ F₂ ψ) X Y n := by
  ext q
  refine QuotientAddGroup.induction_on q (fun x => ?_)
  rw [AddMonoidHom.comp_apply, mapSquare_mk, mapSquare_mk, mapSquare_mk,
    compSquare_inv_app, compSquare_hom_app,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.comp_mapExactFunctor]
  rw [← Ext.mk₀_comp_mk₀ (ψ.inv.app (A.obj X)) (B₂.map (θ.inv.app X)),
    ← Ext.mk₀_comp_mk₀ (B₂.map (θ.hom.app Y)) (ψ.hom.app (A.obj Y))]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

end Composition

section Change

variable {A' : C ⥤ C₁} {B' : D ⥤ D₁} [A'.Additive] [B'.Additive]
  [PreservesFiniteLimits A'] [PreservesFiniteColimits A']
  [PreservesFiniteLimits B'] [PreservesFiniteColimits B']
  (θ' : F ⋙ B' ≅ A' ⋙ F₁) (σ : A ⟶ A') (τ : B ⟶ B')
  (h : θ.hom ≫ whiskerRight σ F₁ = whiskerLeft F τ ≫ θ'.hom)

private theorem change_hom_app (X : C) :
    θ.hom.app X ≫ F₁.map (σ.app X) = τ.app (F.obj X) ≫ θ'.hom.app X := by
  simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app] using
    congrArg (fun a => a.app X) h

private theorem change_inv_app (X : C) :
    θ.inv.app X ≫ τ.app (F.obj X) = F₁.map (σ.app X) ≫ θ'.inv.app X := by
  apply (cancel_mono (θ'.hom.app X)).1
  rw [Category.assoc, ← change_hom_app F A B F₁ θ θ' σ τ h,
    Iso.inv_hom_id_app_assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id]

/-- A commuting change of functor squares gives equality in the mixed-endpoint cokernel.
The endpoint actions use the actual source maps `σ_X, σ_Y`; neither is required to be an
isomorphism. -/
theorem mapSquare_change (X Y : C) (n : ℕ) :
    (postFromSource F₁ (Ext.mk₀ (σ.app Y)) (add_zero n)).comp
        (mapSquare F A B F₁ θ X Y n) =
      (preFromSource F₁ (Ext.mk₀ (σ.app X)) (zero_add n)).comp
        (mapSquare F A' B' F₁ θ' X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun x => ?_)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, mapSquare_mk, mapSquare_mk,
    postFromSource_mk, preFromSource_mk, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero, ← Ext.mk₀_comp_mk₀,
    change_hom_app F A B F₁ θ θ' σ τ h,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp x τ,
    Ext.mk₀_comp_mk₀_assoc, change_inv_app F A B F₁ θ θ' σ τ h,
    ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

end Change

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
