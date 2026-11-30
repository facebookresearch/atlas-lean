/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.ComonadChoice
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Actual adjunction comparison in native coalgebra categories

The native coalgebra category and iso constructor receive the coaction map of a native
comonad morphism. For the canonical comparison of independently supplied adjunctions,
the existing left-adjoint comparison identifies their actual comparison functors.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Comonad

variable {C : Type uC} [Category.{vC} C] {G H J : Comonad C}

/-- A native comonad morphism acts on the native coalgebra coactions. -/
def coalgebraFunctor (φ : G ⟶ H) : G.Coalgebra ⥤ H.Coalgebra where
  obj X := {
    A := X.A
    a := X.a ≫ φ.app X.A
    counit := by rw [Category.assoc, φ.app_ε, X.counit]
    coassoc := by
      change (X.a ≫ φ.app X.A) ≫ H.δ.app X.A =
        (X.a ≫ φ.app X.A) ≫ H.map (X.a ≫ φ.app X.A)
      calc
        _ = (X.a ≫ G.δ.app X.A) ≫ φ.app (G.obj X.A) ≫ H.map (φ.app X.A) := by
          rw [Category.assoc, φ.app_δ]
          simp only [Category.assoc]
        _ = (X.a ≫ G.map X.a) ≫ φ.app (G.obj X.A) ≫ H.map (φ.app X.A) :=
          congrArg (fun f => f ≫ φ.app (G.obj X.A) ≫ H.map (φ.app X.A)) X.coassoc
        _ = X.a ≫ (G.map X.a ≫ φ.app (G.obj X.A)) ≫ H.map (φ.app X.A) := by
          simp only [Category.assoc]
        _ = X.a ≫ (φ.app X.A ≫ H.map X.a) ≫ H.map (φ.app X.A) :=
          congrArg (fun f => X.a ≫ f ≫ H.map (φ.app X.A)) (φ.naturality X.a)
        _ = _ := by simp only [H.map_comp, Category.assoc] }
  map {X Y} f := {
    f := f.f
    h := by
      change (X.a ≫ φ.app X.A) ≫ H.map f.f = f.f ≫ (Y.a ≫ φ.app Y.A)
      calc
        _ = X.a ≫ (φ.app X.A ≫ H.map f.f) := Category.assoc _ _ _
        _ = X.a ≫ (G.map f.f ≫ φ.app Y.A) :=
          congrArg (fun g => X.a ≫ g) (φ.naturality f.f).symm
        _ = (X.a ≫ G.map f.f) ≫ φ.app Y.A := (Category.assoc _ _ _).symm
        _ = (f.f ≫ Y.a) ≫ φ.app Y.A := congrArg (fun g => g ≫ φ.app Y.A) f.h
        _ = _ := Category.assoc _ _ _ }
  map_id X := by rfl
  map_comp f g := by rfl

/-- The coalgebra map retains the actual underlying object. -/
@[simp]
theorem coalgebraFunctor_obj_A (φ : G ⟶ H) (X : G.Coalgebra) :
    ((coalgebraFunctor φ).obj X).A = X.A := rfl

/-- Its coaction is the original coaction followed by the actual comonad component. -/
@[simp]
theorem coalgebraFunctor_obj_a (φ : G ⟶ H) (X : G.Coalgebra) :
    ((coalgebraFunctor φ).obj X).a = X.a ≫ φ.app X.A := rfl

/-- The underlying coefficient morphism remains the given morphism. -/
@[simp]
theorem coalgebraFunctor_map_f (φ : G ⟶ H) {X Y : G.Coalgebra} (f : X ⟶ Y) :
    ((coalgebraFunctor φ).map f).f = f.f := rfl

/-- Forgetting the changed coalgebra is the existing forgetful functor. -/
theorem coalgebraFunctor_comp_forget (φ : G ⟶ H) :
    coalgebraFunctor φ ⋙ H.forget = G.forget := rfl

/-- Identity comonad maps retain the coalgebra through the native identity-carrier iso. -/
def coalgebraFunctorId (G : Comonad C) : coalgebraFunctor (𝟙 G) ≅ 𝟭 G.Coalgebra :=
  NatIso.ofComponents (fun X => Coalgebra.isoMk (Iso.refl X.A) (by
    change (X.a ≫ 𝟙 _) ≫ G.map (𝟙 _) = 𝟙 _ ≫ X.a
    rw [G.map_id, Category.comp_id, Category.comp_id, Category.id_comp])) (by
    intro X Y f
    apply Coalgebra.Hom.ext
    change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
    rw [Category.comp_id, Category.id_comp])

/-- Composition of actual comonad maps composes their coalgebra coaction functors. -/
def coalgebraFunctorComp (φ : G ⟶ H) (ψ : H ⟶ J) :
    coalgebraFunctor φ ⋙ coalgebraFunctor ψ ≅ coalgebraFunctor (φ ≫ ψ) :=
  NatIso.ofComponents (fun X => Coalgebra.isoMk (Iso.refl X.A) (by
    change ((X.a ≫ φ.app X.A) ≫ ψ.app X.A) ≫ J.map (𝟙 _) =
      𝟙 _ ≫ (X.a ≫ (φ.app X.A ≫ ψ.app X.A))
    rw [J.map_id, Category.comp_id, Category.id_comp, Category.assoc])) (by
    intro X Y f
    apply Coalgebra.Hom.ext
    change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
    rw [Category.comp_id, Category.id_comp])

/-- Equal native comonad morphisms give the same coalgebra functor. -/
def coalgebraFunctorEq {φ ψ : G ⟶ H} (h : φ = ψ) : coalgebraFunctor φ ≅ coalgebraFunctor ψ :=
  eqToIso (congrArg coalgebraFunctor h)

/-- An actual comonad iso gives the equivalence of its native coalgebra categories. -/
def coalgebraEquivalence (e : G ≅ H) : G.Coalgebra ≌ H.Coalgebra where
  functor := coalgebraFunctor e.hom
  inverse := coalgebraFunctor e.inv
  unitIso := (coalgebraFunctorComp e.hom e.inv ≪≫
    coalgebraFunctorEq e.hom_inv_id ≪≫ coalgebraFunctorId G).symm
  counitIso := coalgebraFunctorComp e.inv e.hom ≪≫
    coalgebraFunctorEq e.inv_hom_id ≪≫ coalgebraFunctorId H

/-- The forward equivalence uses the actual forward comonad morphism. -/
@[simp]
theorem coalgebraEquivalence_functor (e : G ≅ H) :
    (coalgebraEquivalence e).functor = coalgebraFunctor e.hom := rfl

/-- The inverse equivalence uses the actual inverse comonad morphism. -/
@[simp]
theorem coalgebraEquivalence_inverse (e : G ≅ H) :
    (coalgebraEquivalence e).inverse = coalgebraFunctor e.inv := rfl

/-- An actual comonad iso identifies the two native cofree functors after coaction transport. -/
def cofreeComparisonIso (e : G ≅ H) : G.cofree ⋙ coalgebraFunctor e.hom ≅ H.cofree :=
  NatIso.ofComponents (fun M => Coalgebra.isoMk
    (((comonadToFunctor C).mapIso e).app M) (by
      simpa only [Category.assoc] using (e.hom.app_δ M).symm)) (by
    intro M N f
    apply Coalgebra.Hom.ext
    exact e.hom.naturality f)

/-- The cofree comparison retains the actual forward comonad component. -/
@[simp]
theorem cofreeComparisonIso_hom_app_f (e : G ≅ H) (M : C) :
    ((cofreeComparisonIso e).hom.app M).f = e.hom.app M := rfl

/-- Its inverse retains the actual inverse comonad component. -/
@[simp]
theorem cofreeComparisonIso_inv_app_f (e : G ≅ H) (M : C) :
    ((cofreeComparisonIso e).inv.app M).f = e.inv.app M := rfl

/-- The actual cofree counit is preserved by the comparison's underlying map. -/
@[reassoc]
theorem cofreeComparisonIso_counit (e : G ≅ H) (M : C) :
    ((cofreeComparisonIso e).hom.app M).f ≫ H.ε.app M = G.ε.app M :=
  e.hom.app_ε M

/-- The actual cofree comparison is natural under every coefficient morphism. -/
@[reassoc]
theorem cofreeComparisonIso_naturality (e : G ≅ H) {M N : C} (f : M ⟶ N) :
    G.map f ≫ ((cofreeComparisonIso e).hom.app N).f =
      ((cofreeComparisonIso e).hom.app M).f ≫ H.map f := e.hom.naturality f

section AdjunctionChoice

variable {D : Type uD} [Category.{vD} D]
  {L₀ L₁ : D ⥤ C} {R₀ R₁ : C ⥤ D}
  (a : L₀ ⊣ R₀) (b : L₁ ⊣ R₁) (r : R₀ ≅ R₁)

/-- The actual canonical left comparison commutes with the two comparison coactions. -/
theorem adjunctionChoice_comparison_coaction (X : D) :
    L₀.map (a.unit.app X) ≫ (Adjunction.ComonadChoice.iso a b r).hom.app (L₀.obj X) ≫
        b.toComonad.map ((Adjunction.RightIsoComparison.comparison a b r).hom.app X) =
      (Adjunction.RightIsoComparison.comparison a b r).hom.app X ≫ L₁.map (b.unit.app X) := by
  let c := Adjunction.RightIsoComparison.comparison a b r
  change L₀.map (a.unit.app X) ≫
      (L₀.map (r.hom.app (L₀.obj X)) ≫ c.hom.app (R₁.obj (L₀.obj X))) ≫
        L₁.map (R₁.map (c.hom.app X)) = c.hom.app X ≫ L₁.map (b.unit.app X)
  calc
    _ = L₀.map (a.unit.app X) ≫ L₀.map (r.hom.app (L₀.obj X)) ≫
        (L₀.map (R₁.map (c.hom.app X)) ≫ c.hom.app (R₁.obj (L₁.obj X))) := by
      rw [Category.assoc, c.hom.naturality (R₁.map (c.hom.app X))]
      simp only [Category.assoc]
    _ = L₀.map (a.unit.app X ≫ r.hom.app (L₀.obj X) ≫ R₁.map (c.hom.app X)) ≫
        c.hom.app (R₁.obj (L₁.obj X)) := by
      simp only [L₀.map_comp, Category.assoc]
    _ = L₀.map (b.unit.app X) ≫ c.hom.app (R₁.obj (L₁.obj X)) :=
      congrArg (fun f => L₀.map f ≫ c.hom.app (R₁.obj (L₁.obj X)))
        (Adjunction.RightIsoComparison.unit a b r X)
    _ = _ := c.hom.naturality (b.unit.app X)

/-- The canonical actual adjunction comparison identifies the two native comparison functors. -/
def adjunctionChoiceComparisonIso :
    Comonad.comparison a ⋙ coalgebraFunctor (Adjunction.ComonadChoice.iso a b r).hom ≅
      Comonad.comparison b :=
  NatIso.ofComponents (fun X => Coalgebra.isoMk
    ((Adjunction.RightIsoComparison.comparison a b r).app X)
    (adjunctionChoice_comparison_coaction a b r X)) (by
    intro X Y f
    apply Coalgebra.Hom.ext
    exact (Adjunction.RightIsoComparison.comparison a b r).hom.naturality f)

/-- The comparison's underlying map is precisely the existing canonical left-adjoint map. -/
@[simp]
theorem adjunctionChoiceComparisonIso_hom_app_f (X : D) :
    ((adjunctionChoiceComparisonIso a b r).hom.app X).f =
      (Adjunction.RightIsoComparison.comparison a b r).hom.app X := rfl

/-- Its inverse retains the actual inverse canonical left comparison. -/
@[simp]
theorem adjunctionChoiceComparisonIso_inv_app_f (X : D) :
    ((adjunctionChoiceComparisonIso a b r).inv.app X).f =
      (Adjunction.RightIsoComparison.comparison a b r).inv.app X := rfl

end AdjunctionChoice

end CategoryTheory.Comonad

end
