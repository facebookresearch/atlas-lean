/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.CoEilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Co-Kleisli transport along comonad opmorphisms

For independently sized categories `C` and `D`, comonads `G` on `C` and `H` on `D` and a
functor `F : C ⥤ D`, a comparison `ψ : F ⋙ H ⟶ G ⋙ F` respecting counits and
comultiplications sends a co-Kleisli arrow `f : G X ⟶ Y` to `ψ_X ≫ F(f) : H (F X) ⟶ F Y`.
Compatible carrier transformations act on these transport functors, preserving identities and
vertical composition, and identity and composite comparisons transport through comparison
isomorphisms with identity components. Transport commutes with the right adjoints of the
co-Kleisli adjunctions, and `ψ` compares their left adjoints. An invertible coalgebra
comparison `λ : G ⋙ F ⟶ F ⋙ H` gives such a comparison with components `inv λ_X`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Comonad

open Category

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable (G : Comonad C) (H : Comonad D) (F : C ⥤ D)

/-- For comonads `G` on `C` and `H` on `D` and a functor `F : C ⥤ D`, a co-Kleisli comparison
is a natural transformation `ψ : F ⋙ H ⟶ G ⋙ F` with
`ψ_X ≫ F(ε^G_X) = ε^H_(F X)` and `ψ_X ≫ F(δ^G_X) = δ^H_(F X) ≫ H(ψ_X) ≫ ψ_(G X)` for every
`X : C`. -/
structure CokleisliBaseChange where
  /-- The natural transformation with components `H (F X) ⟶ F (G X)`. -/
  comparison : F ⋙ H.toFunctor ⟶ G.toFunctor ⋙ F
  /-- The counit equation `ψ_X ≫ F(ε^G_X) = ε^H_(F X)`. -/
  counit_app : ∀ X, comparison.app X ≫ F.map (G.ε.app X) = H.ε.app (F.obj X)
  /-- The comultiplication equation `ψ_X ≫ F(δ^G_X) = δ^H_(F X) ≫ H(ψ_X) ≫ ψ_(G X)`. -/
  comultiplication_app : ∀ X,
    comparison.app X ≫ F.map (G.δ.app X) =
      H.δ.app (F.obj X) ≫ H.map (comparison.app X) ≫ comparison.app (G.obj X)

namespace CokleisliBaseChange

variable {G H F}

attribute [reassoc] counit_app comultiplication_app

/-- Transport a co-Kleisli object `X` to `F.obj X.of` and an arrow `f : X ⟶ Y` to
`M.comparison.app X.of ≫ F.map f.of`. -/
def functor (M : CokleisliBaseChange G H F) : Cokleisli G ⥤ Cokleisli H where
  obj X := Cokleisli.mk H (F.obj X.of)
  map {X _} f := ⟨M.comparison.app X.of ≫ F.map f.of⟩
  map_id X := by
    apply Cokleisli.hom_ext
    exact M.counit_app X.of
  map_comp {X Y Z} f g := by
    apply Cokleisli.hom_ext
    change M.comparison.app X.of ≫ F.map ((G.δ.app X.of ≫ G.map f.of) ≫ g.of) =
      (H.δ.app (F.obj X.of) ≫ H.map (M.comparison.app X.of ≫ F.map f.of)) ≫
        (M.comparison.app Y.of ≫ F.map g.of)
    have hnat : H.map (F.map f.of) ≫ M.comparison.app Y.of =
        M.comparison.app (G.obj X.of) ≫ F.map (G.map f.of) :=
      M.comparison.naturality f.of
    simp only [F.map_comp, H.map_comp, Category.assoc]
    rw [M.comultiplication_app_assoc, reassoc_of% hnat]

/-- The carrier of a transported co-Kleisli object is `F.obj X.of`. -/
@[simp]
theorem functor_obj_of (M : CokleisliBaseChange G H F) (X : Cokleisli G) :
    (M.functor.obj X).of = F.obj X.of := rfl

/-- A transported co-Kleisli arrow is represented by `M.comparison.app X.of ≫ F.map f.of`. -/
@[simp]
theorem functor_map_of (M : CokleisliBaseChange G H F) {X Y : Cokleisli G} (f : X ⟶ Y) :
    (M.functor.map f).of = M.comparison.app X.of ≫ F.map f.of := rfl

variable (G) in
/-- The identity co-Kleisli comparison of `G` has carrier functor `𝟭 C` and identity comparison
components. -/
def id : CokleisliBaseChange G G (𝟭 C) where
  comparison := { app := fun _ => 𝟙 _ }
  counit_app := by simp
  comultiplication_app := by simp

variable (G) in
/-- Transport along the identity comparison is isomorphic to the identity functor, with identity
components in both directions. -/
def functorIdIso : (id G).functor ≅ 𝟭 (Cokleisli G) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    apply Cokleisli.hom_ext
    change (G.δ.app X.of ≫ G.map (𝟙 (G.obj X.of) ≫ f.of)) ≫ G.ε.app Y.of =
      (G.δ.app X.of ≫ G.map (G.ε.app X.of)) ≫ f.of
    simp)

variable {K : Comonad E} {Q : D ⥤ E}

/-- The composite comparison has carrier `F ⋙ Q` and component
`N.comparison.app (F.obj X) ≫ Q.map (M.comparison.app X)`. -/
def comp (M : CokleisliBaseChange G H F) (N : CokleisliBaseChange H K Q) :
    CokleisliBaseChange G K (F ⋙ Q) where
  comparison :=
    { app := fun X => N.comparison.app (F.obj X) ≫ Q.map (M.comparison.app X)
      naturality := by
        intro X Y f
        have hm : H.map (F.map f) ≫ M.comparison.app Y =
            M.comparison.app X ≫ F.map (G.map f) := M.comparison.naturality f
        have hn : K.map (Q.map (F.map f)) ≫ N.comparison.app (F.obj Y) =
            N.comparison.app (F.obj X) ≫ Q.map (H.map (F.map f)) :=
          N.comparison.naturality (F.map f)
        simp only [Functor.comp_map, Category.assoc]
        rw [reassoc_of% hn, ← Q.map_comp, hm, Q.map_comp] }
  counit_app X := by
    change (N.comparison.app (F.obj X) ≫ Q.map (M.comparison.app X)) ≫
      Q.map (F.map (G.ε.app X)) = K.ε.app (Q.obj (F.obj X))
    rw [Category.assoc, ← Q.map_comp, M.counit_app, N.counit_app]
  comultiplication_app X := by
    change (N.comparison.app (F.obj X) ≫ Q.map (M.comparison.app X)) ≫
        Q.map (F.map (G.δ.app X)) =
      K.δ.app (Q.obj (F.obj X)) ≫
        K.map (N.comparison.app (F.obj X) ≫ Q.map (M.comparison.app X)) ≫
          (N.comparison.app (F.obj (G.obj X)) ≫ Q.map (M.comparison.app (G.obj X)))
    have hnat : K.map (Q.map (M.comparison.app X)) ≫ N.comparison.app (F.obj (G.obj X)) =
        N.comparison.app (H.obj (F.obj X)) ≫ Q.map (H.map (M.comparison.app X)) :=
      N.comparison.naturality (M.comparison.app X)
    rw [Category.assoc, ← Q.map_comp, M.comultiplication_app, Q.map_comp, Q.map_comp,
      N.comultiplication_app_assoc, K.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hnat]

/-- Transport along a composite comparison is isomorphic to the composite of the transports, with
identity components in both directions. -/
def functorCompIso (M : CokleisliBaseChange G H F) (N : CokleisliBaseChange H K Q) :
    (M.comp N).functor ≅ M.functor ⋙ N.functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    apply Cokleisli.hom_ext
    change (K.δ.app (Q.obj (F.obj X.of)) ≫ K.map ((N.comparison.app (F.obj X.of) ≫
        Q.map (M.comparison.app X.of)) ≫ Q.map (F.map f.of))) ≫ K.ε.app (Q.obj (F.obj Y.of)) =
      (K.δ.app (Q.obj (F.obj X.of)) ≫ K.map (K.ε.app (Q.obj (F.obj X.of)))) ≫
        (N.comparison.app (F.obj X.of) ≫ Q.map (M.comparison.app X.of ≫ F.map f.of))
    simp)

variable {F₁ F₂ F₃ : C ⥤ D}

/-- A natural transformation `α : F₁ ⟶ F₂` satisfying
`H(α_X) ≫ N.ψ_X = M.ψ_X ≫ α_(G X)` for each carrier object `X`. -/
structure TwoCell (M : CokleisliBaseChange G H F₁) (N : CokleisliBaseChange G H F₂) where
  /-- The carrier natural transformation `F₁ ⟶ F₂`. -/
  carrier : F₁ ⟶ F₂
  /-- The square `H(α_X) ≫ N.ψ_X = M.ψ_X ≫ α_(G X)`. -/
  compatibility_app : ∀ X,
    H.map (carrier.app X) ≫ N.comparison.app X = M.comparison.app X ≫ carrier.app (G.obj X)

namespace TwoCell

variable {M : CokleisliBaseChange G H F₁} {N : CokleisliBaseChange G H F₂}
variable {P : CokleisliBaseChange G H F₃}

/-- Compatible transformations are determined by their carrier natural transformations. -/
@[ext]
theorem ext {α β : TwoCell M N} (h : α.carrier = β.carrier) : α = β := by
  cases α; cases β; cases h; rfl

/-- The identity compatible transformation has identity carrier components. -/
def id (M : CokleisliBaseChange G H F₁) : TwoCell M M where
  carrier := 𝟙 F₁
  compatibility_app := by simp

/-- Vertical composition has carrier `α.carrier ≫ β.carrier`. -/
def comp (α : TwoCell M N) (β : TwoCell N P) : TwoCell M P where
  carrier := α.carrier ≫ β.carrier
  compatibility_app X := by
    simp only [NatTrans.comp_app, H.map_comp, Category.assoc]
    rw [β.compatibility_app, reassoc_of% α.compatibility_app]

/-- A compatible transformation acts on transported co-Kleisli categories with component
the pure arrow `H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of` at `X`. -/
def natTrans (α : TwoCell M N) : M.functor ⟶ N.functor where
  app X := ⟨H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of⟩
  naturality {X Y} f := by
    apply Cokleisli.hom_ext
    change (H.δ.app (F₁.obj X.of) ≫ H.map (M.comparison.app X.of ≫ F₁.map f.of)) ≫
        (H.ε.app (F₁.obj Y.of) ≫ α.carrier.app Y.of) =
      (H.δ.app (F₁.obj X.of) ≫ H.map (H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of)) ≫
        (N.comparison.app X.of ≫ F₂.map f.of)
    have hε : H.map (M.comparison.app X.of ≫ F₁.map f.of) ≫ H.ε.app (F₁.obj Y.of) =
        H.ε.app (H.obj (F₁.obj X.of)) ≫ M.comparison.app X.of ≫ F₁.map f.of :=
      H.ε.naturality (M.comparison.app X.of ≫ F₁.map f.of)
    have hα : F₁.map f.of ≫ α.carrier.app Y.of = α.carrier.app (G.obj X.of) ≫ F₂.map f.of :=
      α.carrier.naturality f.of
    simp only [Category.assoc]
    rw [reassoc_of% hε, Comonad.left_counit_assoc, H.map_comp, Category.assoc,
      reassoc_of% α.compatibility_app, Comonad.right_counit_assoc, hα]

/-- The component of the induced transformation is represented by
`H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of`. -/
@[simp]
theorem natTrans_app_of (α : TwoCell M N) (X : Cokleisli G) :
    (α.natTrans.app X).of = H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of := rfl

/-- The identity compatible transformation induces the identity transformation. -/
@[simp]
theorem natTrans_id (M : CokleisliBaseChange G H F₁) : (id M).natTrans = 𝟙 M.functor := by
  ext X
  change H.ε.app (F₁.obj X.of) ≫ 𝟙 (F₁.obj X.of) = H.ε.app (F₁.obj X.of)
  simp

/-- The induced transformations preserve vertical composition. -/
@[simp]
theorem natTrans_comp (α : TwoCell M N) (β : TwoCell N P) :
    (α.comp β).natTrans = α.natTrans ≫ β.natTrans := by
  ext X
  change H.ε.app (F₁.obj X.of) ≫ (α.carrier.app X.of ≫ β.carrier.app X.of) =
    (H.δ.app (F₁.obj X.of) ≫ H.map (H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of)) ≫
      (H.ε.app (F₂.obj X.of) ≫ β.carrier.app X.of)
  have hε : H.map (H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of) ≫ H.ε.app (F₂.obj X.of) =
      H.ε.app (H.obj (F₁.obj X.of)) ≫ H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of :=
    H.ε.naturality (H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of)
  simp only [Category.assoc]
  rw [reassoc_of% hε, Comonad.left_counit_assoc]

end TwoCell

/-- Co-Kleisli transport commutes with the right adjoints of the co-Kleisli adjunctions. Both
functors send `X` to the co-Kleisli object on `F.obj X`; the forward and inverse comparison
components are identity arrows, represented by `H.ε.app (F.obj X)`. -/
def toCokleisliIso (M : CokleisliBaseChange G H F) :
    F ⋙ Cokleisli.Adjunction.toCokleisli H ≅ Cokleisli.Adjunction.toCokleisli G ⋙ M.functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    apply Cokleisli.hom_ext
    change (H.δ.app (F.obj X) ≫ H.map (H.ε.app (F.obj X) ≫ F.map f)) ≫ H.ε.app (F.obj Y) =
      (H.δ.app (F.obj X) ≫ H.map (H.ε.app (F.obj X))) ≫
        (M.comparison.app X ≫ F.map (G.ε.app X ≫ f))
    simp [M.counit_app_assoc])

/-- The comparison `ψ` gives a transformation between the left adjoints of the co-Kleisli
adjunctions, with component `M.comparison.app X.of : H (F X) ⟶ F (G X)` at `X`. -/
def fromCokleisliHom (M : CokleisliBaseChange G H F) :
    M.functor ⋙ Cokleisli.Adjunction.fromCokleisli H ⟶
      Cokleisli.Adjunction.fromCokleisli G ⋙ F where
  app X := M.comparison.app X.of
  naturality {X Y} f := by
    change (H.δ.app (F.obj X.of) ≫ H.map (M.comparison.app X.of ≫ F.map f.of)) ≫
        M.comparison.app Y.of =
      M.comparison.app X.of ≫ F.map (G.δ.app X.of ≫ G.map f.of)
    have hnat : H.map (F.map f.of) ≫ M.comparison.app Y.of =
        M.comparison.app (G.obj X.of) ≫ F.map (G.map f.of) :=
      M.comparison.naturality f.of
    rw [F.map_comp, M.comultiplication_app_assoc, H.map_comp]
    simp only [Category.assoc]
    rw [hnat]

end CokleisliBaseChange

namespace StrongCoEMBaseChange

variable {G H F}

/-- The inverse of an invertible coalgebra comparison `λ : G ⋙ F ≅ F ⋙ H` is a co-Kleisli
comparison, with component `inv λ_X : H (F X) ⟶ F (G X)`. -/
def toCokleisliBaseChange (M : StrongCoEMBaseChange G H F) : CokleisliBaseChange G H F where
  comparison := M.comparisonIso.inv
  counit_app X := by
    rw [← M.counit_app]
    exact M.comparisonIso.inv_hom_id_app_assoc X _
  comultiplication_app X := by
    have h : M.comparisonIso.hom.app X ≫ H.δ.app (F.obj X) =
        F.map (G.δ.app X) ≫ M.comparisonIso.hom.app (G.obj X) ≫
          H.map (M.comparisonIso.hom.app X) :=
      M.comultiplication_app X
    rw [← cancel_epi (M.comparisonIso.hom.app X), Iso.hom_inv_id_app_assoc,
      reassoc_of% h]
    simp [← H.map_comp_assoc]

/-- The inverse comparison of a strong base change has component `inv λ_X`. -/
@[simp]
theorem toCokleisliBaseChange_comparison_app (M : StrongCoEMBaseChange G H F) (X : C) :
    M.toCokleisliBaseChange.comparison.app X = M.comparisonIso.inv.app X := rfl

variable {F₁ F₂ : C ⥤ D}

/-- A compatible transformation of the coalgebra comparisons of two strong base changes, with
the same carrier transformation, as a compatible transformation of their inverse comparisons;
its square is `H(α_X) ≫ inv N.λ_X = inv M.λ_X ≫ α_(G X)`. -/
def toCokleisliTwoCell {M : StrongCoEMBaseChange G H F₁} {N : StrongCoEMBaseChange G H F₂}
    (α : CoEMBaseChange.TwoCell M.toCoEMBaseChange N.toCoEMBaseChange) :
    CokleisliBaseChange.TwoCell M.toCokleisliBaseChange N.toCokleisliBaseChange where
  carrier := α.carrier
  compatibility_app X := by
    have h : M.comparisonIso.hom.app X ≫ H.map (α.carrier.app X) =
        α.carrier.app (G.obj X) ≫ N.comparisonIso.hom.app X :=
      α.compatibility_app X
    change H.map (α.carrier.app X) ≫ N.comparisonIso.inv.app X =
      M.comparisonIso.inv.app X ≫ α.carrier.app (G.obj X)
    apply (cancel_epi (M.comparisonIso.hom.app X)).1
    rw [reassoc_of% h]
    simp

/-- For a strong base change with comparison `λ`, the transformation between the left adjoints
of the co-Kleisli adjunctions is invertible, with forward component `inv λ_(X.of)` at `X` and
inverse component `λ_(X.of)`. -/
def fromCokleisliIso (M : StrongCoEMBaseChange G H F) :
    M.toCokleisliBaseChange.functor ⋙ Cokleisli.Adjunction.fromCokleisli H ≅
      Cokleisli.Adjunction.fromCokleisli G ⋙ F :=
  NatIso.ofComponents (fun X => M.comparisonIso.symm.app X.of)
    (fun f => M.toCokleisliBaseChange.fromCokleisliHom.naturality f)

end StrongCoEMBaseChange

end CategoryTheory.Comonad
