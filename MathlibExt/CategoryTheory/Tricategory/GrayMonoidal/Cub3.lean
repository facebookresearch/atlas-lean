/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Representable

import MathlibExt.CategoryTheory.Transport

/-!
# Three-variable cubical functors and heterogeneous postcomposition

This module is the arity-3 analogue of the machinery `Representable.lean` sets up for
`Cub.postcomp`.  Its three source variables share an ambient Gray universe tower, while its target
and the successive targets of postcomposition may inhabit independent towers.  The associated
`cub₃Functor` remains ambient-specialized, as required by the ordinary category of bundled strict
2-categories at a fixed universe level.
-/

@[expose] public section

universe v w x vD wD xD vE wE xE vK wK xK

namespace CategoryTheory.GrayMonoidal

open Bicategory CategoryTheory.Gray

noncomputable section

/-! ## Auxiliary lemma for the ternary hexagon -/

/-- `map_comp`, iterated once.  `eqToHom_conj_inj` needs the *three*-factor version for the
hexagon, whose two sides are composites of three 1-cells. -/
private lemma strictFunctor_map_comp₃ {A C : Type*} [Bicategory A] [Bicategory.Strict A]
    [Bicategory C] [Bicategory.Strict C] {objF : A → C} (F : StrictFunctor A C objF)
    {w x y z : A} (a : w ⟶ x) (b : x ⟶ y) (c : y ⟶ z) :
    F.map (a ≫ b ≫ c) = F.map a ≫ F.map b ≫ F.map c := by
  rw [F.map_comp, F.map_comp]

/-! ## Three-variable cubical functors, bundled -/

/-- A cubical functor of three variables between bundled strict 2-categories (Gurski Prop 5.2.3,
including the `abc → cba` hexagon). -/
structure Cub₃ (A B C : Gray.{x, w, v}) (D : Gray.{xD, wD, vD}) where
  /-- The action on objects. -/
  obj : A → B → C → D
  /-- Gurski Prop 5.2.3. -/
  cubical : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj

namespace Cub₃

variable {A B C : Gray.{x, w, v}}

/-- Extensionality for `CubicalData₃`.  The three families of strict 2-functors index the types of
the three interchangers, hence the `HEq`s; in every application below they are `heq_of_eq` of an
equation that typechecks because the two families are *definitionally* equal. -/
lemma cubicalData₃_ext {D : Gray.{xD, wD, vD}} {obj : A → B → C → D}
    {P Q : CubicalData₃ A.α B.α C.α D.α obj} (h₁ : P.m₁ = Q.m₁) (h₂ : P.m₂ = Q.m₂)
    (h₃ : P.m₃ = Q.m₃) (e₁₂ : HEq P.γ₁₂ Q.γ₁₂) (e₁₃ : HEq P.γ₁₃ Q.γ₁₃) (e₂₃ : HEq P.γ₂₃ Q.γ₂₃) :
    P = Q := by
  obtain ⟨_, _, _, _, _, _⟩ := P
  obtain ⟨_, _, _, _, _, _⟩ := Q
  dsimp only at h₁ h₂ h₃ e₁₂ e₁₃ e₂₃
  subst h₁; subst h₂; subst h₃
  obtain rfl := eq_of_heq e₁₂
  obtain rfl := eq_of_heq e₁₃
  obtain rfl := eq_of_heq e₂₃
  rfl

/-- Extensionality for `CubicalFunctor₃`: the four axiom fields are `Prop`s, so they are free. -/
lemma cubicalFunctor₃_ext {D : Gray.{xD, wD, vD}} {obj : A → B → C → D}
    {P Q : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj}
    (h : P.toCubicalData₃ = Q.toCubicalData₃) : P = Q := by
  cases P; cases Q; cases h; rfl

/-- Extensionality for `Cub₃`: the object map and the cubical structure. -/
lemma ext {D : Gray.{xD, wD, vD}} {F F' : Cub₃ A B C D} (hobj : F.obj = F'.obj)
    (h : HEq F.cubical F'.cubical) : F = F' := by
  cases F; cases F'
  dsimp only at hobj h
  subst hobj; cases h; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of a three-variable cubical functor with a strict 2-functor.

Each of the fifteen two-variable obligations is the corresponding obligation of `F` with `G.map₂`
applied and the `eqToHom`s pushed past `map₂_whiskerLeft` / `map₂_whiskerRight`.  The three
five-obligation bundles are literally `isCubical_postcomp` on the three restrictions — the
restriction of the postcomposite *is* the postcomposite of the restriction, definitionally.  The
hexagon is the same recipe with
`strictFunctor_map_comp₃` in place of `map_comp`, its two sides being three-factor composites.

The target of `G` may live in an independent Gray universe tower. -/
def postcomp {D : Gray.{xD, wD, vD}} {E : Gray.{xE, wE, vE}} (F : Cub₃ A B C D)
    (G : Gray.Hom D E) : Cub₃ A B C E where
  obj a b c := G.obj (F.obj a b c)
  cubical :=
    { m₁ := fun x₂ x₃ => (F.cubical.m₁ x₂ x₃).comp G.functor
      m₂ := fun x₁ x₃ => (F.cubical.m₂ x₁ x₃).comp G.functor
      m₃ := fun x₁ x₂ => (F.cubical.m₃ x₁ x₂).comp G.functor
      γ₁₂ := fun x₃ {_ _} f {_ _} g =>
        eqToIso (G.functor.map_comp _ _).symm ≪≫ G.functor.map₂Iso (F.cubical.γ₁₂ x₃ f g) ≪≫
          eqToIso (G.functor.map_comp _ _)
      γ₁₃ := fun x₂ {_ _} f {_ _} h =>
        eqToIso (G.functor.map_comp _ _).symm ≪≫ G.functor.map₂Iso (F.cubical.γ₁₃ x₂ f h) ≪≫
          eqToIso (G.functor.map_comp _ _)
      γ₂₃ := fun x₁ {_ _} g {_ _} h =>
        eqToIso (G.functor.map_comp _ _).symm ≪≫ G.functor.map₂Iso (F.cubical.γ₂₃ x₁ g h) ≪≫
          eqToIso (G.functor.map_comp _ _)
      isCubical₁₂ := fun x₃ => isCubical_postcomp _ (F.cubical.isCubical₁₂ x₃) G
      isCubical₁₃ := fun x₂ => isCubical_postcomp _ (F.cubical.isCubical₁₃ x₂) G
      isCubical₂₃ := fun x₁ => isCubical_postcomp _ (F.cubical.isCubical₂₃ x₁) G
      hexagon := by
        intro a₁ a₁' f₁ a₂ a₂' f₂ a₃ a₃' f₃
        dsimp only [CategoryTheory.Gray.StrictFunctor.comp]
        refine eqToHom_conj_inj (strictFunctor_map_comp₃ G.functor _ _ _)
          (strictFunctor_map_comp₃ G.functor _ _ _).symm ?_
        have h := congrArg (fun t => G.functor.map₂ t) (F.cubical.hexagon f₁ f₂ f₃)
        simp only [StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft,
          StrictFunctor.map₂_whiskerRight, StrictFunctor.map₂_eqToHom, StrictFunctor.map₂Iso_hom,
          Iso.trans_hom, eqToIso.hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
          Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, Category.assoc,
          eqToHom_trans, eqToHom_trans_assoc] at h ⊢
        exact h }

@[simp] lemma postcomp_obj {D : Gray.{xD, wD, vD}} {E : Gray.{xE, wE, vE}}
    (F : Cub₃ A B C D) (G : Gray.Hom D E) (a : A) (b : B) (c : C) :
    (F.postcomp G).obj a b c = G.obj (F.obj a b c) := rfl

/-- Postcomposing with the identity does nothing.  Everything but the three interchangers is
`rfl`; each of those picks up a `𝟙 ≫ _ ≫ 𝟙`. -/
lemma postcomp_id {D : Gray.{xD, wD, vD}} (F : Cub₃ A B C D) : F.postcomp (𝟙 D) = F := by
  obtain ⟨o, ⟨⟨m₁, m₂, m₃, g₁₂, g₁₃, g₂₃⟩, i₁₂, i₁₃, i₂₃, hx⟩⟩ := F
  refine Cub₃.ext rfl (heq_of_eq (cubicalFunctor₃_ext (cubicalData₃_ext rfl rfl rfl
    (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_))))
  · funext x₃ a a' f b b' g
    ext
    change 𝟙 _ ≫ (g₁₂ x₃ f g).hom ≫ 𝟙 _ = (g₁₂ x₃ f g).hom
    simp
  · funext x₂ a a' f c c' h
    ext
    change 𝟙 _ ≫ (g₁₃ x₂ f h).hom ≫ 𝟙 _ = (g₁₃ x₂ f h).hom
    simp
  · funext x₁ b b' g c c' h
    ext
    change 𝟙 _ ≫ (g₂₃ x₁ g h).hom ≫ 𝟙 _ = (g₂₃ x₁ g h).hom
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Heterogeneous postcomposition is functorial across three independently-sized targets. -/
lemma postcomp_compH {D : Gray.{xD, wD, vD}} {E : Gray.{xE, wE, vE}}
    {K : Gray.{xK, wK, vK}} (F : Cub₃ A B C D) (G : Gray.Hom D E) (H : Gray.Hom E K) :
    F.postcomp (Gray.Hom.comp G H) = (F.postcomp G).postcomp H := by
  refine Cub₃.ext rfl (heq_of_eq (cubicalFunctor₃_ext (cubicalData₃_ext rfl rfl rfl
    (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_))))
  · funext x₃ a a' f b b' g
    ext
    dsimp only [postcomp, Gray.Hom.comp, CategoryTheory.Gray.StrictFunctor.comp]
    simp only [Iso.trans_hom, eqToIso.hom, StrictFunctor.map₂Iso_hom, StrictFunctor.map₂_comp,
      StrictFunctor.map₂_eqToHom]
    exact eqToHom_regroup _ _ _ _ _ _ _
  · funext x₂ a a' f c c' h
    ext
    dsimp only [postcomp, Gray.Hom.comp, CategoryTheory.Gray.StrictFunctor.comp]
    simp only [Iso.trans_hom, eqToIso.hom, StrictFunctor.map₂Iso_hom, StrictFunctor.map₂_comp,
      StrictFunctor.map₂_eqToHom]
    exact eqToHom_regroup _ _ _ _ _ _ _
  · funext x₁ b b' g c c' h
    ext
    dsimp only [postcomp, Gray.Hom.comp, CategoryTheory.Gray.StrictFunctor.comp]
    simp only [Iso.trans_hom, eqToIso.hom, StrictFunctor.map₂Iso_hom, StrictFunctor.map₂_comp,
      StrictFunctor.map₂_eqToHom]
    exact eqToHom_regroup _ _ _ _ _ _ _

/-- Same-level compatibility wrapper for category-theoretic clients and rewriting. -/
lemma postcomp_comp {D E K : Gray.{xD, wD, vD}} (F : Cub₃ A B C D) (G : D ⟶ E)
    (H : E ⟶ K) : F.postcomp (G ≫ H) = (F.postcomp G).postcomp H :=
  F.postcomp_compH G H

end Cub₃

/-- The functor `D ↦ Cub₃(A, B, C; D)`.

Functoriality of `Cub₃.postcomp`, exactly as for `cubFunctor`: both laws are structure equalities
whose `m₁`/`m₂`/`m₃` components are `rfl`, and only the three interchangers need the `eqToIso`
bookkeeping to collapse.  This ordinary functor remains ambient-specialized: its sources and
varying target inhabit one `Gray`. -/
def cub₃Functor (A B C : Gray.{x, w, v}) : Gray.{x, w, v} ⥤ Type max v w x where
  obj D := Cub₃ A B C D
  map G := TypeCat.ofHom fun F => Cub₃.postcomp F G
  map_id := by intros; ext F; exact F.postcomp_id
  map_comp := by intros; ext F; exact F.postcomp_comp _ _

/-- Evaluation of `cub₃Functor` on a morphism is postcomposition. -/
lemma cub₃Functor_map_apply {A B C D E : Gray.{x, w, v}} (H : D ⟶ E) (P : Cub₃ A B C D) :
    (cub₃Functor A B C).map H P = P.postcomp H := rfl

end
end CategoryTheory.GrayMonoidal
