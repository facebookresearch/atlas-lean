/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelFamily
public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelSquare
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Exact functor squares on cokernel families

An actual commuting square of exact additive functors gives a natural map
between the corresponding Ext-image cokernel families, after the actual
source endpoint reindexing. Native universe lifts place the two additive
group families in a common universe without identifying their Ext worlds.
Composition, units and graded source actions are computed from the original
quotient maps. No resulting quotient map is assumed to be invertible.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD uC₁ vC₁ uD₁ vD₁ uC₂ vC₂ uD₂ vD₂
  eC eD eC₁ eD₁ eC₂ eD₂ w a b

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

private def liftAddHom {P : Type a} {Q : Type b} [AddCommGroup P] [AddCommGroup Q]
    (f : P →+ Q) : ULift.{w} P →+ ULift.{w} Q :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp (f.comp AddEquiv.ulift.toAddMonoidHom)

private theorem family_map_hom
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q) :
    ((family F n).map f).hom =
      (postFromSource F (Ext.mk₀ f.2) (add_zero n)).comp
        (preFromSource F (Ext.mk₀ f.1.unop) (zero_add n)) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  rw [family_map_mk, preFromSource_mk, postFromSource_mk,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]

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

/-- The actual quotient-square map with its two Ext universes retained by native lifts. -/
def squareComponent (n : ℕ) (P : Cᵒᵖ × C) :
    ULift.{w} (Cokernel F P.1.unop P.2 n) →+
      ULift.{w} (Cokernel F₁ (A.obj P.1.unop) (A.obj P.2) n) :=
  liftAddHom (mapSquare F A B F₁ θ P.1.unop P.2 n)

/-- A lifted representative is sent to the actual native square representative. -/
@[simp]
theorem squareComponent_mk (n : ℕ) (P : Cᵒᵖ × C)
    (z : Ext.{eD} (F.obj P.1.unop) (F.obj P.2) n) :
    squareComponent F A B F₁ θ n P (ULift.up (z : Cokernel F P.1.unop P.2 n)) =
      ULift.up (((Ext.mk₀ (θ.inv.app P.1.unop)).comp (z.mapExactFunctor B)
        (zero_add n)).comp (Ext.mk₀ (θ.hom.app P.2)) (add_zero n) :
          Cokernel F₁ (A.obj P.1.unop) (A.obj P.2) n) := by
  change ULift.up (mapSquare F A B F₁ θ P.1.unop P.2 n
    (z : Cokernel F P.1.unop P.2 n)) = _
  rw [mapSquare_mk]

private theorem square_map_endpoint (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q) :
    (mapSquare F A B F₁ θ Q.1.unop Q.2 n).comp ((family F n).map f).hom =
      (((Functor.prod A.op A ⋙ family F₁ n).map f).hom).comp
        (mapSquare F A B F₁ θ P.1.unop P.2 n) := by
  rw [family_map_hom]
  change (mapSquare F A B F₁ θ Q.1.unop Q.2 n).comp
      ((postFromSource F (Ext.mk₀ f.2) (add_zero n)).comp
        (preFromSource F (Ext.mk₀ f.1.unop) (zero_add n))) =
    (((family F₁ n).map ((Functor.prod A.op A).map f)).hom).comp
      (mapSquare F A B F₁ θ P.1.unop P.2 n)
  rw [family_map_hom]
  have hp := mapSquare_postFromSource F A B F₁ θ
    (X := Q.1.unop) (Ext.mk₀ f.2) (add_zero n)
  have hl := mapSquare_preFromSource F A B F₁ θ
    (Y := P.2) (Ext.mk₀ f.1.unop) (zero_add n)
  simp only [Ext.mapExactFunctor_mk₀] at hp hl
  rw [← AddMonoidHom.comp_assoc, hp, AddMonoidHom.comp_assoc, hl,
    ← AddMonoidHom.comp_assoc]

/-- The square comparison is a natural transformation between the lifted endpoint families. -/
def squareFamily (n : ℕ) :
    family F n ⋙ AddCommGrpCat.uliftFunctor.{max w eD eD₁, eD} ⟶
      (Functor.prod A.op A ⋙ family F₁ n) ⋙
        AddCommGrpCat.uliftFunctor.{max w eD eD₁, eD₁} where
  app P := AddCommGrpCat.ofHom (squareComponent F A B F₁ θ n P)
  naturality {P Q} f := by
    ext q
    apply ULift.ext
    change mapSquare F A B F₁ θ Q.1.unop Q.2 n
        (((family F n).map f).hom q.down) =
      ((Functor.prod A.op A ⋙ family F₁ n).map f).hom
        (mapSquare F A B F₁ θ P.1.unop P.2 n q.down)
    exact DFunLike.congr_fun (square_map_endpoint F A B F₁ θ n f) q.down

section Composition

variable {C₂ : Type uC₂} [Category.{vC₂} C₂] [Abelian C₂] [HasExt.{eC₂} C₂]
  {D₂ : Type uD₂} [Category.{vD₂} D₂] [Abelian D₂] [HasExt.{eD₂} D₂]
  (A₂ : C₁ ⥤ C₂) (B₂ : D₁ ⥤ D₂) (F₂ : C₂ ⥤ D₂)
  [A₂.Additive] [B₂.Additive] [F₂.Additive]
  [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
  [PreservesFiniteLimits B₂] [PreservesFiniteColimits B₂]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  (ψ : F₁ ⋙ B₂ ≅ A₂ ⋙ F₂)

/-- Successive family-square components agree with the component of the actual composite square. -/
theorem squareComponent_comp (n : ℕ) (P : Cᵒᵖ × C)
    (q : ULift.{w} (Cokernel F P.1.unop P.2 n)) :
    squareComponent F₁ A₂ B₂ F₂ ψ n ((Functor.prod A.op A).obj P)
        (squareComponent F A B F₁ θ n P q) =
      squareComponent F (A ⋙ A₂) (B ⋙ B₂) F₂
        (compSquare F A B F₁ θ A₂ B₂ F₂ ψ) n P q := by
  apply ULift.ext
  change mapSquare F₁ A₂ B₂ F₂ ψ (A.obj P.1.unop) (A.obj P.2) n
    (mapSquare F A B F₁ θ P.1.unop P.2 n q.down) = _
  exact DFunLike.congr_fun
    (mapSquare_comp F A B F₁ θ A₂ B₂ F₂ ψ P.1.unop P.2 n) q.down

private theorem endpoint_comp :
    Functor.prod A.op A ⋙ Functor.prod A₂.op A₂ =
      Functor.prod (A ⋙ A₂).op (A ⋙ A₂) := rfl

/-- The natural square comparisons compose with native functor association and actual endpoint composition.
The three Ext worlds are retained in one explicitly chosen common value universe. -/
theorem squareFamily_comp (n : ℕ) :
    let U₀ := AddCommGrpCat.uliftFunctor.{max w eD eD₁ eD₂, eD}
    let U₁ := AddCommGrpCat.uliftFunctor.{max w eD eD₁ eD₂, eD₁}
    let U₂ := AddCommGrpCat.uliftFunctor.{max w eD eD₁ eD₂, eD₂}
    let E₁ := Functor.prod A.op A
    let E₂ := Functor.prod A₂.op A₂
    let K₀ := family F n
    let K₁ := family F₁ n
    let K₂ := family F₂ n
    let Φ₁ : K₀ ⋙ U₀ ⟶ (E₁ ⋙ K₁) ⋙ U₁ := squareFamily F A B F₁ θ n
    let Φ₂ : K₁ ⋙ U₁ ⟶ (E₂ ⋙ K₂) ⋙ U₂ := squareFamily F₁ A₂ B₂ F₂ ψ n
    let Φ₁₂ : K₀ ⋙ U₀ ⟶ (Functor.prod (A ⋙ A₂).op (A ⋙ A₂) ⋙ K₂) ⋙ U₂ :=
      squareFamily F (A ⋙ A₂) (B ⋙ B₂) F₂
        (compSquare F A B F₁ θ A₂ B₂ F₂ ψ) n
    Φ₁ ≫ (Functor.associator E₁ K₁ U₁).hom ≫ whiskerLeft E₁ Φ₂ ≫
        (Functor.associator E₁ (E₂ ⋙ K₂) U₂).inv ≫
        whiskerRight (Functor.associator E₁ E₂ K₂).inv U₂ ≫
        eqToHom (congrArg (fun E => (E ⋙ K₂) ⋙ U₂) (endpoint_comp A A₂)) = Φ₁₂ := by
  dsimp only
  ext P q
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.map_id, Category.id_comp, Category.comp_id]
  change squareComponent F₁ A₂ B₂ F₂ ψ n ((Functor.prod A.op A).obj P)
    (squareComponent F A B F₁ θ n P q) =
      squareComponent F (A ⋙ A₂) (B ⋙ B₂) F₂
        (compSquare F A B F₁ θ A₂ B₂ F₂ ψ) n P q
  exact squareComponent_comp F A B F₁ θ A₂ B₂ F₂ ψ n P q

end Composition

/-- The family component for the unit exact-functor square is the identity on every actual class. -/
theorem squareComponent_unit (n : ℕ) (P : Cᵒᵖ × C)
    (q : ULift.{w} (Cokernel F P.1.unop P.2 n)) :
    squareComponent F (𝟭 C) (𝟭 D) F (unitSquare F) n P q = q := by
  apply ULift.ext
  change mapSquare F (𝟭 C) (𝟭 D) F (unitSquare F) P.1.unop P.2 n q.down = q.down
  rw [mapSquare_unit]
  rfl

/-- Lifted family-square components preserve arbitrary graded right source actions. -/
theorem squareComponent_post {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m)
    (q : ULift.{w} (Cokernel F X Y n)) :
    squareComponent F A B F₁ θ m (Opposite.op X, Z)
        (ULift.up (postFromSource F γ h q.down)) =
      ULift.up (postFromSource F₁ (γ.mapExactFunctor A) h
        (squareComponent F A B F₁ θ n (Opposite.op X, Y) q).down) := by
  apply ULift.ext
  exact DFunLike.congr_fun (mapSquare_postFromSource F A B F₁ θ γ h) q.down

/-- Lifted family-square components preserve arbitrary graded left source actions. -/
theorem squareComponent_pre {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m)
    (q : ULift.{w} (Cokernel F X Y n)) :
    squareComponent F A B F₁ θ m (Opposite.op W, Y)
        (ULift.up (preFromSource F φ h q.down)) =
      ULift.up (preFromSource F₁ (φ.mapExactFunctor A) h
        (squareComponent F A B F₁ θ n (Opposite.op X, Y) q).down) := by
  apply ULift.ext
  exact DFunLike.congr_fun (mapSquare_preFromSource F A B F₁ θ φ h) q.down

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
