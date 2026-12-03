/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Coalgebra transport along comonad comparisons

For independently sized categories `C` and `D`, a comparison `F G ⟶ H F` respecting
counits and comultiplications sends a `G`-coalgebra `(A,a)` to
`(F A, F(a) ≫ λ_A)`. Compatible carrier transformations lift to coalgebra
transformations. Identity and composite transports have identity carrier comparisons.
An invertible comparison also identifies transported cofree coalgebras with cofree
coalgebras. A carrier adjunction lifts when its unit and counit satisfy the stated squares.
No limits, monadicity, topos, or geometric model assumptions are imposed.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Comonad

open Category

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (G : Comonad C) (H : Comonad D) (F : C ⥤ D)

/-- A natural comparison `λ : G ⋙ F ⟶ F ⋙ H` with laws
`λ_X ≫ H.ε_(F X) = F(G.ε_X)` and
`λ_X ≫ H.δ_(F X) = F(G.δ_X) ≫ λ_(G X) ≫ H(λ_X)` for every `X : C`. -/
structure CoEMBaseChange where
  /-- The natural transformation with components `F(G X) ⟶ H(F X)`. -/
  comparison : G.toFunctor ⋙ F ⟶ F ⋙ H.toFunctor
  /-- The counit equation `λ_X ≫ ε^H_(F X) = F(ε^G_X)`. -/
  counit_app : ∀ X,
    comparison.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X)
  /-- The comultiplication equation `λ_X ≫ δ^H_(F X) = F(δ^G_X) ≫ λ_(G X) ≫ H(λ_X)`. -/
  comultiplication_app : ∀ X,
    comparison.app X ≫ H.δ.app (F.obj X) =
      F.map (G.δ.app X) ≫ comparison.app (G.obj X) ≫ H.map (comparison.app X)

namespace CoEMBaseChange

variable {G H F}

attribute [reassoc] counit_app comultiplication_app

/-- Transport `(A,a)` to `(F A, F(a) ≫ λ_A)`; its counit and coassociativity
laws follow from the comparison laws and those of `A`. -/
def liftObj (M : CoEMBaseChange G H F) (A : G.Coalgebra) : H.Coalgebra where
  A := F.obj A.A
  a := F.map A.a ≫ M.comparison.app A.A
  counit := by
    rw [Category.assoc, M.counit_app, ← F.map_comp, A.counit, F.map_id]
  coassoc := by
    rw [Category.assoc, M.comultiplication_app]
    simp only [← F.map_comp_assoc]
    rw [A.coassoc]
    simp only [F.map_comp, Category.assoc]
    have hnat : F.map (G.map A.a) ≫ M.comparison.app (G.obj A.A) =
        M.comparison.app A.A ≫ H.map (F.map A.a) :=
      M.comparison.naturality A.a
    rw [reassoc_of% hnat, H.map_comp]

/-- Transport a coalgebra morphism `f` by `F.map f.f` on carriers. -/
def liftMap (M : CoEMBaseChange G H F) {A B : G.Coalgebra} (f : A ⟶ B) :
    M.liftObj A ⟶ M.liftObj B where
  f := F.map f.f
  h := by
    change (F.map A.a ≫ M.comparison.app A.A) ≫ H.map (F.map f.f) =
      F.map f.f ≫ (F.map B.a ≫ M.comparison.app B.A)
    have hnat : F.map (G.map f.f) ≫ M.comparison.app B.A =
        M.comparison.app A.A ≫ H.map (F.map f.f) :=
      M.comparison.naturality f.f
    rw [Category.assoc, ← hnat, ← F.map_comp_assoc, f.h,
      F.map_comp, Category.assoc]

/-- Coalgebra transport sends `(A,a)` to `(F A,F(a) ≫ λ_A)` and `f` to `F(f)`.
It preserves identities and composition by the corresponding laws of `F`. -/
def lift (M : CoEMBaseChange G H F) : G.Coalgebra ⥤ H.Coalgebra where
  obj := M.liftObj
  map := M.liftMap
  map_id A := by
    apply Coalgebra.Hom.ext
    exact F.map_id A.A
  map_comp f g := by
    apply Coalgebra.Hom.ext
    exact F.map_comp f.f g.f

/-- Forgetting transported coalgebras gives exactly `G.forget ⋙ F`. -/
@[simp]
theorem lift_comp_forget (M : CoEMBaseChange G H F) :
    M.lift ⋙ H.forget = G.forget ⋙ F := rfl

/-- Identity base change has identity carrier functor and identity comparison components. -/
def id (G : Comonad C) : CoEMBaseChange G G (𝟭 C) where
  comparison := { app := fun _ => 𝟙 _ }
  counit_app := by simp
  comultiplication_app := by simp

/-- The lift of identity base change is naturally isomorphic to the identity functor;
both directions have identity carrier components. -/
def liftIdIso (G : Comonad C) : (id G).lift ≅ 𝟭 G.Coalgebra :=
  NatIso.ofComponents
    (fun A => Coalgebra.isoMk (Iso.refl _) (by simp [lift, liftObj, id]))
    (by
      intro A B f
      apply Coalgebra.Hom.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      simp)

variable {E : Type u₃} [Category.{v₃} E]
variable {K : Comonad E} {Q : D ⥤ E}

/-- Compose comparisons with component `Q(λ_X) ≫ ν_(F X)` and carrier `F ⋙ Q`.
The counit and comultiplication equations follow from those of the two comparisons. -/
def comp (M : CoEMBaseChange G H F) (N : CoEMBaseChange H K Q) :
    CoEMBaseChange G K (F ⋙ Q) where
  comparison :=
    { app := fun X => Q.map (M.comparison.app X) ≫ N.comparison.app (F.obj X)
      naturality := by
        intro X Y f
        simp only [Functor.comp_map, Category.assoc]
        have hm : F.map (G.map f) ≫ M.comparison.app Y =
            M.comparison.app X ≫ H.map (F.map f) := M.comparison.naturality f
        have hn : Q.map (H.map (F.map f)) ≫ N.comparison.app (F.obj Y) =
            N.comparison.app (F.obj X) ≫ K.map (Q.map (F.map f)) :=
          N.comparison.naturality (F.map f)
        rw [← Q.map_comp_assoc, hm, Q.map_comp, Category.assoc, hn] }
  counit_app := by
    intro X
    change (Q.map (M.comparison.app X) ≫ N.comparison.app (F.obj X)) ≫
      K.ε.app (Q.obj (F.obj X)) = Q.map (F.map (G.ε.app X))
    rw [Category.assoc, N.counit_app, ← Q.map_comp, M.counit_app]
  comultiplication_app := by
    intro X
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [Category.assoc, N.comultiplication_app]
    rw [← Q.map_comp_assoc, M.comultiplication_app]
    simp only [Q.map_comp, K.map_comp, Category.assoc]
    have hnat : Q.map (H.map (M.comparison.app X)) ≫
        N.comparison.app (H.obj (F.obj X)) =
      N.comparison.app (F.obj (G.obj X)) ≫ K.map (Q.map (M.comparison.app X)) :=
      N.comparison.naturality (M.comparison.app X)
    rw [reassoc_of% hnat]

/-- The lift of a composite comparison is naturally isomorphic to the composite lifts;
its hom and inverse components are identity carrier maps. -/
def liftCompIso (M : CoEMBaseChange G H F) (N : CoEMBaseChange H K Q) :
    (M.comp N).lift ≅ M.lift ⋙ N.lift :=
  NatIso.ofComponents
    (fun A => Coalgebra.isoMk (Iso.refl _) (by
      simp [lift, liftObj, comp, Category.assoc]))
    (by
      intro A B f
      apply Coalgebra.Hom.ext
      change Q.map (F.map f.f) ≫ 𝟙 _ = 𝟙 _ ≫ Q.map (F.map f.f)
      simp)

variable {F₁ F₂ F₃ : C ⥤ D}

/-- A natural transformation `α : F₁ ⟶ F₂` satisfying
`λ_X ≫ H(α_X) = α_(G X) ≫ ν_X` for each carrier object `X`. -/
structure TwoCell (M : CoEMBaseChange G H F₁) (N : CoEMBaseChange G H F₂) where
  /-- The carrier natural transformation `F₁ ⟶ F₂`. -/
  carrier : F₁ ⟶ F₂
  /-- The square `M.λ_X ≫ H(α_X) = α_(G X) ≫ N.λ_X`. -/
  compatibility_app : ∀ X,
    M.comparison.app X ≫ H.map (carrier.app X) =
      carrier.app (G.obj X) ≫ N.comparison.app X

namespace TwoCell

variable {M : CoEMBaseChange G H F₁} {N : CoEMBaseChange G H F₂}
variable {P : CoEMBaseChange G H F₃}

/-- Compatible transformations are determined by their carrier natural transformations. -/
@[ext]
theorem ext (α β : TwoCell M N) (h : α.carrier = β.carrier) : α = β := by
  cases α; cases β; cases h; rfl

/-- The identity compatible transformation has identity carrier components. -/
def id (M : CoEMBaseChange G H F₁) : TwoCell M M where
  carrier := 𝟙 F₁
  compatibility_app := by simp

/-- Vertical composition has carrier `α.carrier ≫ β.carrier`. -/
def comp (α : TwoCell M N) (β : TwoCell N P) : TwoCell M P where
  carrier := α.carrier ≫ β.carrier
  compatibility_app := by
    intro X
    dsimp only [NatTrans.comp_app]
    rw [H.map_comp, ← Category.assoc, α.compatibility_app, Category.assoc,
      β.compatibility_app, Category.assoc]

variable {Q₁ Q₂ : D ⥤ E}
variable {M₁ : CoEMBaseChange G H F₁} {M₂ : CoEMBaseChange G H F₂}
variable {N₁ : CoEMBaseChange H K Q₁} {N₂ : CoEMBaseChange H K Q₂}

/-- Horizontal composition has carrier component
`β_(F₁ X) ≫ Q₂(α_X)` and compares the two composite base changes. -/
def hcomp (α : TwoCell M₁ M₂) (β : TwoCell N₁ N₂) :
    TwoCell (M₁.comp N₁) (M₂.comp N₂) where
  carrier := α.carrier ◫ β.carrier
  compatibility_app := by
    intro X
    rw [NatTrans.hcomp_app, NatTrans.hcomp_app]
    change (Q₁.map (M₁.comparison.app X) ≫ N₁.comparison.app (F₁.obj X)) ≫
        K.map (β.carrier.app (F₁.obj X) ≫ Q₂.map (α.carrier.app X)) =
      (β.carrier.app (F₁.obj (G.obj X)) ≫ Q₂.map (α.carrier.app (G.obj X))) ≫
        (Q₂.map (M₂.comparison.app X) ≫ N₂.comparison.app (F₂.obj X))
    rw [K.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% β.compatibility_app (F₁.obj X)]
    have hβnat : Q₁.map (M₁.comparison.app X) ≫ β.carrier.app (H.obj (F₁.obj X)) =
        β.carrier.app (F₁.obj (G.obj X)) ≫ Q₂.map (M₁.comparison.app X) :=
      β.carrier.naturality (M₁.comparison.app X)
    rw [reassoc_of% hβnat]
    have hnat := N₂.comparison.naturality (α.carrier.app X)
    simp only [Functor.comp_map] at hnat
    rw [← hnat, ← Q₂.map_comp_assoc, α.compatibility_app, Q₂.map_comp]
    simp only [Category.assoc]

/-- A compatible transformation lifts with component carrier map `α_(A.A)`.
Its coalgebra square is the compatibility square composed with the naturality square at `A.a`. -/
def lift (α : TwoCell M N) : M.lift ⟶ N.lift where
  app A :=
    { f := α.carrier.app A.A
      h := by
        change (F₁.map A.a ≫ M.comparison.app A.A) ≫ H.map (α.carrier.app A.A) =
          α.carrier.app A.A ≫ (F₂.map A.a ≫ N.comparison.app A.A)
        rw [Category.assoc, α.compatibility_app, ← Category.assoc,
          α.carrier.naturality, Category.assoc] }
  naturality := by
    intro A B f
    apply Coalgebra.Hom.ext
    exact α.carrier.naturality f.f

/-- Coalgebra lifting preserves identity compatible transformations. -/
@[simp]
theorem lift_id (M : CoEMBaseChange G H F₁) : (id M).lift = 𝟙 M.lift := by
  ext A; rfl

/-- Coalgebra lifting preserves vertical composition. -/
@[simp]
theorem lift_comp (α : TwoCell M N) (β : TwoCell N P) :
    (α.comp β).lift = α.lift ≫ β.lift := by
  ext A; rfl

/-- Coalgebra lifting carries horizontal composition to horizontal composition conjugated by
`liftCompIso`: `lift(α ◫ β) = c₁.hom ≫ (lift α ◫ lift β) ≫ c₂.inv`. -/
theorem lift_hcomp (α : TwoCell M₁ M₂) (β : TwoCell N₁ N₂) :
    (α.hcomp β).lift =
      (M₁.liftCompIso N₁).hom ≫ (α.lift ◫ β.lift) ≫ (M₂.liftCompIso N₂).inv := by
  ext A
  simp [lift, hcomp, CoEMBaseChange.liftCompIso, CoEMBaseChange.lift,
    CoEMBaseChange.liftObj, CoEMBaseChange.liftMap, NatIso.ofComponents, Coalgebra.isoMk]

/-- An isomorphism `e : F₁ ≅ F₂` whose forward map satisfies the compatible square
lifts to a coalgebra isomorphism. Its inverse component has carrier `e.inv.app A.A`. -/
def liftIso (e : F₁ ≅ F₂)
    (compatibility_app : ∀ X,
      M.comparison.app X ≫ H.map (e.hom.app X) =
        e.hom.app (G.obj X) ≫ N.comparison.app X) : M.lift ≅ N.lift :=
  NatIso.ofComponents
    (fun A => Coalgebra.isoMk (e.app A.A) (by
      change (F₁.map A.a ≫ M.comparison.app A.A) ≫ H.map (e.hom.app A.A) =
        e.hom.app A.A ≫ (F₂.map A.a ≫ N.comparison.app A.A)
      rw [Category.assoc, compatibility_app, ← Category.assoc,
        e.hom.naturality, Category.assoc]))
    (by intro A B f; apply Coalgebra.Hom.ext; exact e.hom.naturality f.f)

end TwoCell

/-- Given `adj : F ⊣ Q`, the lifts are adjoint if its unit and counit are compatible squares:
`G(η_X) = η_(G X) ≫ (M.comp N).λ_X` and
`(N.comp M).λ_Y ≫ H(ε_Y) = ε_(H Y)`. The lifted unit and counit have those carrier components,
and both triangle identities are inherited from `adj`. -/
def liftAdjunction {Q : D ⥤ C} (M : CoEMBaseChange G H F) (N : CoEMBaseChange H G Q)
    (adj : F ⊣ Q)
    (unitCompatibility : ∀ X,
      (id G).comparison.app X ≫ G.map (adj.unit.app X) =
        adj.unit.app (G.obj X) ≫ (M.comp N).comparison.app X)
    (counitCompatibility : ∀ X,
      (N.comp M).comparison.app X ≫ H.map (adj.counit.app X) =
        adj.counit.app (H.obj X) ≫ (id H).comparison.app X) :
    M.lift ⊣ N.lift where
  unit := (liftIdIso G).inv ≫
    (TwoCell.lift ⟨adj.unit, unitCompatibility⟩) ≫ (liftCompIso M N).hom
  counit := (liftCompIso N M).inv ≫
    (TwoCell.lift ⟨adj.counit, counitCompatibility⟩) ≫ (liftIdIso H).hom
  left_triangle_components A := by
    apply Coalgebra.Hom.ext
    change F.map (𝟙 A.A ≫ adj.unit.app A.A ≫ 𝟙 _) ≫
      (𝟙 _ ≫ adj.counit.app (F.obj A.A) ≫ 𝟙 _) = 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact adj.left_triangle_components A.A
  right_triangle_components A := by
    apply Coalgebra.Hom.ext
    change (𝟙 _ ≫ adj.unit.app (Q.obj A.A) ≫ 𝟙 _) ≫
      Q.map (𝟙 _ ≫ adj.counit.app A.A ≫ 𝟙 _) = 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact adj.right_triangle_components A.A

end CoEMBaseChange

/-- A coalgebra comparison with invertibility of its inherited natural transformation.
Its counit and comultiplication laws are precisely those of `CoEMBaseChange`. -/
structure StrongCoEMBaseChange extends CoEMBaseChange G H F where
  /-- Invertibility of the comparison `G ⋙ F ⟶ F ⋙ H`. -/
  comparison_isIso : IsIso comparison

attribute [instance] StrongCoEMBaseChange.comparison_isIso

namespace StrongCoEMBaseChange

variable {G H F}

/-- The natural isomorphism derived from the inherited invertible comparison. -/
def comparisonIso (M : StrongCoEMBaseChange G H F) :
    G.toFunctor ⋙ F ≅ F ⋙ H.toFunctor := asIso M.comparison

/-- Strong transport is the coalgebra functor of the inherited comparison. -/
def lift (M : StrongCoEMBaseChange G H F) : G.Coalgebra ⥤ H.Coalgebra :=
  M.toCoEMBaseChange.lift

/-- Strong transport identifies the transported cofree coalgebra with the target cofree one.
At `X`, the hom carrier is `λ_X` and the inverse carrier is `inv λ_X`. -/
def cofreeIso (M : StrongCoEMBaseChange G H F) :
    G.cofree ⋙ M.lift ≅ F ⋙ H.cofree :=
  NatIso.ofComponents
    (fun X => Coalgebra.isoMk (M.comparisonIso.app X) (by
      change (F.map (G.δ.app X) ≫ M.comparison.app (G.obj X)) ≫
        H.map (M.comparison.app X) = M.comparison.app X ≫ H.δ.app (F.obj X)
      simpa only [Category.assoc] using (M.comultiplication_app X).symm))
    (by intro X Y f; apply Coalgebra.Hom.ext; exact M.comparison.naturality f)

/-- Forgetting strong coalgebra transport gives exactly the carrier transport. -/
@[simp]
theorem lift_comp_forget (M : StrongCoEMBaseChange G H F) :
    M.lift ⋙ H.forget = G.forget ⋙ F := rfl

/-- Identity strong transport has identity comparison components. -/
def id (G : Comonad C) : StrongCoEMBaseChange G G (𝟭 C) where
  toCoEMBaseChange := CoEMBaseChange.id G
  comparison_isIso := by
    let _ : ∀ X, IsIso ((CoEMBaseChange.id G).comparison.app X) := fun _ => by
      change IsIso (𝟙 _)
      infer_instance
    exact NatIso.isIso_of_isIso_app _

/-- Strong comparisons compose with carrier component `Q(λ_X) ≫ ν_(F X)`;
the inherited invertibility proves invertibility of this composite. -/
def comp {E : Type u₃} [Category.{v₃} E] {K : Comonad E} {Q : D ⥤ E}
    (M : StrongCoEMBaseChange G H F) (N : StrongCoEMBaseChange H K Q) :
    StrongCoEMBaseChange G K (F ⋙ Q) where
  toCoEMBaseChange := M.toCoEMBaseChange.comp N.toCoEMBaseChange
  comparison_isIso := by
    let _ : ∀ X,
        IsIso ((M.toCoEMBaseChange.comp N.toCoEMBaseChange).comparison.app X) := fun X => by
      change IsIso (Q.map (M.comparison.app X) ≫ N.comparison.app (F.obj X))
      infer_instance
    exact NatIso.isIso_of_isIso_app _

end StrongCoEMBaseChange

end CategoryTheory.Comonad
