/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Free-image attachments under a fixed object

Freely map both chosen attaching cofans, then paste with the counit pushout.
The resulting attachment is on the original morphism in the under category.
-/

@[expose] public section

noncomputable section

universe w t v u

open CategoryTheory Limits

namespace HomotopicalAlgebra.UnderFreeImageAttachCells

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] (D : C)

/-- The structure map of the actual free object is the left injection. -/
theorem costar_root (A : C) : ((Under.costar D).obj A).hom = coprod.inl := by
  change coprod.inl ≫ coprod.desc coprod.inl (𝟙 (D ⨿ A)) = coprod.inl
  simp

/-- The actual free image on carriers uses the identity on the common root. -/
theorem costar_map_right {A B : C} (g : A ⟶ B) :
    ((Under.costar D).map g).right = coprod.map (𝟙 D) g := rfl

/-- The actual unit is the injection of the free summand. -/
theorem costar_unit (A : C) : (Under.costarAdjForget D).unit.app A = coprod.inr := by
  rw [Under.costarAdjForget, Adjunction.comp_unit_app]
  change (coprod.inr ≫ 𝟙 (D ⨿ A)) ≫ 𝟙 (D ⨿ A) = coprod.inr
  simp only [Category.comp_id]

/-- The actual free map carries the root injection to the root injection. -/
@[reassoc]
theorem inl_costarMap {A B : C} (g : A ⟶ B) :
    coprod.inl ≫ ((Under.costar D).map g).right = coprod.inl := by
  change coprod.inl ≫ coprod.map (𝟙 D) g = coprod.inl
  rw [coprod.inl_map, Category.id_comp]

/-- The actual free map acts on the free summand by the original map. -/
@[reassoc]
theorem inr_costarMap {A B : C} (g : A ⟶ B) :
    coprod.inr ≫ ((Under.costar D).map g).right = g ≫ coprod.inr :=
  coprod.inr_map _ _

/-- On the free summand, the actual counit is the identity. -/
@[reassoc]
theorem inr_costarCounit (U : Under D) :
    coprod.inr ≫ ((Under.costarAdjForget D).counit.app U).right = 𝟙 U.right := by
  have unit_eq := costar_unit D U.right
  calc
    _ = (Under.costarAdjForget D).unit.app U.right ≫
        (Under.forget D).map ((Under.costarAdjForget D).counit.app U) :=
      congrArg (fun l => l ≫ ((Under.costarAdjForget D).counit.app U).right) unit_eq.symm
    _ = _ := (Under.costarAdjForget D).right_triangle_components U

/-- On the root summand, the actual counit reads the given structure map. -/
@[reassoc]
theorem inl_costarCounit (U : Under D) :
    coprod.inl ≫ ((Under.costarAdjForget D).counit.app U).right = U.hom := by
  calc
    _ = ((Under.costar D).obj U.right).hom ≫
        ((Under.costarAdjForget D).counit.app U).right :=
      congrArg (fun l => l ≫ ((Under.costarAdjForget D).counit.app U).right)
        (costar_root D U.right).symm
    _ = _ := Under.w _

/-- Precomposition by a free map reads the original map on the free summand. -/
theorem inr_costarMap_comp {A B : C} {W : Under D} (f : A ⟶ B)
    (g : (Under.costar D).obj B ⟶ W) :
    coprod.inr ≫ (((Under.costar D).map f) ≫ g).right =
      f ≫ (coprod.inr ≫ g.right) := by
  calc
    _ = (coprod.inr ≫ ((Under.costar D).map f).right) ≫ g.right :=
      (Category.assoc _ _ _).symm
    _ = (f ≫ coprod.inr) ≫ g.right :=
      congrArg (fun l => l ≫ g.right) (inr_costarMap D f)
    _ = _ := Category.assoc _ _ _

private theorem mate_counit_comp {U V : Under D} (f : U ⟶ V) :
    ((Under.costarAdjForget D).homEquiv U.right V)
      ((Under.costarAdjForget D).counit.app U ≫ f) = f.right := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  exact (congrArg (fun l => l ≫ f.right)
    ((Under.costarAdjForget D).right_triangle_components U)).trans (Category.id_comp _)

/-- The counit square on the supplied original under-arrow is a pushout. -/
theorem counit_isPushout {U V : Under D} (f : U ⟶ V) :
    IsPushout ((Under.costarAdjForget D).counit.app U) ((Under.costar D).map f.right)
      f ((Under.costarAdjForget D).counit.app V) := by
  let adj := Under.costarAdjForget D
  have w : adj.counit.app U ≫ f = (Under.costar D).map f.right ≫ adj.counit.app V :=
    (adj.counit.naturality f).symm
  refine IsPushout.of_isColimit
    (PushoutCocone.isColimitAux' (PushoutCocone.mk f (adj.counit.app V) w) ?_)
  intro s
  let k := (adj.homEquiv V.right s.pt) s.inr
  have hk : f.right ≫ k = s.inl.right := by
    have h := congrArg (adj.homEquiv U.right s.pt) s.condition
    change adj.homEquiv U.right s.pt (adj.counit.app U ≫ s.inl) =
      adj.homEquiv U.right s.pt ((Under.costar D).map f.right ≫ s.inr) at h
    rw [mate_counit_comp D, adj.homEquiv_naturality_left] at h
    exact h.symm
  have hroot : V.hom ≫ k = s.pt.hom := by
    rw [← Under.w f, Category.assoc, hk, Under.w]
  refine ⟨Under.homMk k hroot, ?_, ?_, ?_⟩
  · apply Under.UnderMorphism.ext
    exact hk
  · apply (adj.homEquiv V.right s.pt).injective
    exact mate_counit_comp D (Under.homMk k hroot)
  · intro m _ hm
    apply Under.UnderMorphism.ext
    exact (mate_counit_comp D m).symm.trans
      (congrArg (adj.homEquiv V.right s.pt) hm)

/-- The actual image of a chosen dependent cofan under the free functor. -/
@[implicit_reducible]
def freeCofan {E : Type w} {A : E → C} (s : Cofan A) :
    Cofan (fun e => (Under.costar D).obj (A e)) :=
  Cofan.mk ((Under.costar D).obj s.pt) (fun e => (Under.costar D).map (s.inj e))

/-- The original cofan universal property is preserved by the free left adjoint. -/
def freeCofanIsColimit {E : Type w} {A : E → C} (s : Cofan A) (hs : IsColimit s) :
    IsColimit (freeCofan D s) :=
  isColimitCofanMkObjOfIsColimit (Under.costar D) A s.inj
    (IsColimit.ofIsoColimit hs (Cofan.ext (Iso.refl _) (by simp)))

variable {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}
  {U V : Under D} {f : U ⟶ V}

/-- Attach the same occurrences along the original stage map using the actual free labels. -/
@[implicit_reducible]
def attachment (c : AttachCells.{w} g f.right) :
    AttachCells.{w} (fun a => (Under.costar D).map (g a)) f where
  ι := c.ι
  π := c.π
  cofan₁ := freeCofan D c.cofan₁
  cofan₂ := freeCofan D c.cofan₂
  isColimit₁ := freeCofanIsColimit D c.cofan₁ c.isColimit₁
  isColimit₂ := freeCofanIsColimit D c.cofan₂ c.isColimit₂
  m := (Under.costar D).map c.m
  hm e := by
    change (Under.costar D).map (c.cofan₁.inj e) ≫ (Under.costar D).map c.m =
      (Under.costar D).map (g (c.π e)) ≫ (Under.costar D).map (c.cofan₂.inj e)
    rw [← Functor.map_comp, ← Functor.map_comp, c.hm]
  g₁ := (Under.costar D).map c.g₁ ≫ (Under.costarAdjForget D).counit.app U
  g₂ := (Under.costar D).map c.g₂ ≫ (Under.costarAdjForget D).counit.app V
  isPushout := (c.isPushout.map (Under.costar D)).paste_horiz (counit_isPushout D f)

variable (c : AttachCells.{w} g f.right)

/-- The original source cofan injection is mapped by the actual free functor. -/
theorem source_inj (e : c.ι) :
    (attachment D c).cofan₁.inj e = (Under.costar D).map (c.cofan₁.inj e) := rfl

/-- The original target cofan injection is mapped by the actual free functor. -/
theorem target_inj (e : c.ι) :
    (attachment D c).cofan₂.inj e = (Under.costar D).map (c.cofan₂.inj e) := rfl

/-- The source attaching leg retains the original source structure map. -/
@[reassoc]
theorem source_root : coprod.inl ≫ (attachment D c).g₁.right = U.hom := by
  rw [← costar_root D c.cofan₁.pt]
  exact Under.w _

/-- The target attaching leg retains the original target structure map. -/
@[reassoc]
theorem target_root : coprod.inl ≫ (attachment D c).g₂.right = V.hom := by
  rw [← costar_root D c.cofan₂.pt]
  exact Under.w _

/-- Restriction to the original source apices recovers the original attaching map. -/
@[reassoc]
theorem source_free_leg : coprod.inr ≫ (attachment D c).g₁.right = c.g₁ :=
  (inr_costarMap_comp D c.g₁ ((Under.costarAdjForget D).counit.app U)).trans <|
    (congrArg (fun k => c.g₁ ≫ k) (inr_costarCounit D U)).trans (Category.comp_id _)

/-- Restriction to the original target apices recovers the original attaching map. -/
@[reassoc]
theorem target_free_leg : coprod.inr ≫ (attachment D c).g₂.right = c.g₂ :=
  (inr_costarMap_comp D c.g₂ ((Under.costarAdjForget D).counit.app V)).trans <|
    (congrArg (fun k => c.g₂ ≫ k) (inr_costarCounit D V)).trans (Category.comp_id _)

end HomotopicalAlgebra.UnderFreeImageAttachCells
