/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Frobenius monads

A Frobenius monad is a Frobenius algebra object in the monoidal category of endofunctors: one
endofunctor carries compatible monad and comonad structures, and multiplication is a morphism of
bicomodules.  Equivalently, the two ways to insert comultiplication next to multiplication agree
with `μ ≫ δ`.

Keeping a literally shared endofunctor is useful for internal algebra.  It avoids transports
through an arbitrary functor isomorphism and makes Frobenius equations directly consumable by
Eilenberg--Moore, Kleisli, and doctrinal-adjunction constructions.
-/

noncomputable section

open CategoryTheory

@[expose] public section

namespace CategoryTheory

universe v u

variable (C : Type u) [Category.{v} C]

variable {C}

/-- Separability data for an arbitrary monad.  The section of multiplication is required to be a
morphism for both regular monad actions; the two equations are the componentwise form of the
usual `T`-bimodule condition. -/
structure Monad.Separable (F : Monad C) where
  /-- A natural section of monad multiplication. -/
  section_ : F.toFunctor ⟶ F.toFunctor ⋙ F.toFunctor
  section_mul : ∀ X, section_.app X ≫ F.μ.app X = 𝟙 (F.obj X)
  outer : ∀ X,
    F.μ.app X ≫ section_.app X =
      section_.app (F.obj X) ≫ F.map (F.μ.app X)
  inner : ∀ X,
    F.μ.app X ≫ section_.app X =
      F.map (section_.app X) ≫ F.μ.app (F.obj X)

/-- Coseparability data for an arbitrary comonad.  The retraction of comultiplication is required
to be a morphism for both regular comonad coactions. -/
structure Comonad.Coseparable (F : Comonad C) where
  /-- A natural retraction of comonad comultiplication. -/
  retraction_ : F.toFunctor ⋙ F.toFunctor ⟶ F.toFunctor
  comul_retraction : ∀ X, F.δ.app X ≫ retraction_.app X = 𝟙 (F.obj X)
  outer : ∀ X,
    retraction_.app X ≫ F.δ.app X =
      F.δ.app (F.obj X) ≫ F.map (retraction_.app X)
  inner : ∀ X,
    retraction_.app X ≫ F.δ.app X =
      F.map (F.δ.app X) ≫ retraction_.app (F.obj X)

variable (C)

/-- A Frobenius algebra object in endofunctors of `C`, equivalently a monad and comonad on the
same endofunctor satisfying the two Frobenius interchange laws. -/
structure FrobeniusMonad extends Monad C where
  /-- Counit of the comonad structure. -/
  ε : toFunctor ⟶ 𝟭 C
  /-- Comultiplication of the comonad structure. -/
  δ : toFunctor ⟶ toFunctor ⋙ toFunctor
  coassoc : ∀ X, δ.app _ ≫ toFunctor.map (δ.app X) = δ.app _ ≫ δ.app _ := by
    cat_disch
  left_counit : ∀ X : C, δ.app X ≫ ε.app (toFunctor.obj X) = 𝟙 _ := by
    cat_disch
  right_counit : ∀ X : C, δ.app X ≫ toFunctor.map (ε.app X) = 𝟙 _ := by
    cat_disch
  /-- Multiplication followed by comultiplication equals comultiplication in the left factor
followed by functorial multiplication. -/
  frobenius_left : ∀ X,
    μ.app X ≫ δ.app X = δ.app (toFunctor.obj X) ≫ toFunctor.map (μ.app X) := by
    cat_disch
  /-- Multiplication followed by comultiplication equals functorial comultiplication followed by
multiplication in the left factor. -/
  frobenius_right : ∀ X,
    μ.app X ≫ δ.app X = toFunctor.map (δ.app X) ≫ μ.app (toFunctor.obj X) := by
    cat_disch

namespace FrobeniusMonad

variable {C}

universe v₂ u₂

variable {D : Type u₂} [Category.{v₂} D]

/-- An ambidextrous adjunction `L ⊣ R ⊣ L` canonically makes `R L` a Frobenius monad.  The two
Frobenius equations are respectively naturality of the second unit and of the first counit. -/
def ofAmbiadjunction {L : C ⥤ D} {R : D ⥤ C}
    (h : L ⊣ R) (k : R ⊣ L) : FrobeniusMonad C where
  toFunctor := L ⋙ R
  η := h.unit
  μ := h.toMonad.μ
  assoc := h.toMonad.assoc
  left_unit := h.toMonad.left_unit
  right_unit := h.toMonad.right_unit
  ε := k.counit
  δ := k.toComonad.δ
  coassoc := k.toComonad.coassoc
  left_counit := k.toComonad.left_counit
  right_counit := k.toComonad.right_counit
  frobenius_left X := by
    change R.map (h.counit.app (L.obj X)) ≫
        R.map (k.unit.app (L.obj X)) =
      R.map (k.unit.app (L.obj (R.obj (L.obj X)))) ≫
        R.map (L.map (R.map (h.counit.app (L.obj X))))
    rw [← R.map_comp, ← R.map_comp]
    exact congrArg (fun q ↦ R.map q) (k.unit.naturality (h.counit.app (L.obj X)))
  frobenius_right X := by
    change R.map (h.counit.app (L.obj X)) ≫
        R.map (k.unit.app (L.obj X)) =
      R.map (L.map (R.map (k.unit.app (L.obj X)))) ≫
        R.map (h.counit.app (L.obj (R.obj (L.obj X))))
    rw [← R.map_comp, ← R.map_comp]
    exact congrArg (fun q ↦ R.map q) (h.counit.naturality (k.unit.app (L.obj X))).symm

/-- Forget a Frobenius structure to its comonad. -/
abbrev toComonad (F : FrobeniusMonad C) : Comonad C where
  toFunctor := F.toFunctor
  ε := F.ε
  δ := F.δ
  coassoc := F.coassoc
  left_counit := F.left_counit
  right_counit := F.right_counit

@[simp]
theorem toComonad_toFunctor (F : FrobeniusMonad C) : F.toComonad.toFunctor = F.toFunctor := rfl

@[simp]
theorem toComonad_ε (F : FrobeniusMonad C) : F.toComonad.ε = F.ε := rfl

@[simp]
theorem toComonad_δ (F : FrobeniusMonad C) : F.toComonad.δ = F.δ := rfl

/-- Restrict the endofunctor of a Frobenius monad to a full subcategory that it preserves. -/
def restrictFunctor (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) : P.FullSubcategory ⥤ P.FullSubcategory :=
  P.lift (P.ι ⋙ F.toFunctor) (fun X => hP X.obj X.property)

@[simp]
theorem restrictFunctor_obj_obj (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (X : P.FullSubcategory) :
    ((F.restrictFunctor P hP).obj X).obj = F.obj X.obj := rfl

@[simp]
theorem restrictFunctor_map_hom (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    ((F.restrictFunctor P hP).map f).hom = F.map f.hom := rfl

/-- Every Frobenius monad restricts to a full subcategory preserved by its endofunctor.  All monad,
comonad, and Frobenius equations are inherited through fullness. -/
def restrictTo (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) : FrobeniusMonad P.FullSubcategory where
  toFunctor := F.restrictFunctor P hP
  η := (P.fullyFaithfulι.whiskeringRight _).preimage (Functor.whiskerLeft P.ι F.η)
  μ := (P.fullyFaithfulι.whiskeringRight _).preimage (Functor.whiskerLeft P.ι F.μ)
  assoc X := by
    apply ObjectProperty.hom_ext
    exact F.assoc X.obj
  left_unit X := by
    apply ObjectProperty.hom_ext
    exact F.left_unit X.obj
  right_unit X := by
    apply ObjectProperty.hom_ext
    exact F.right_unit X.obj
  ε := (P.fullyFaithfulι.whiskeringRight _).preimage (Functor.whiskerLeft P.ι F.ε)
  δ := (P.fullyFaithfulι.whiskeringRight _).preimage (Functor.whiskerLeft P.ι F.δ)
  coassoc X := by
    apply ObjectProperty.hom_ext
    exact F.coassoc X.obj
  left_counit X := by
    apply ObjectProperty.hom_ext
    exact F.left_counit X.obj
  right_counit X := by
    apply ObjectProperty.hom_ext
    exact F.right_counit X.obj
  frobenius_left X := by
    apply ObjectProperty.hom_ext
    exact F.frobenius_left X.obj
  frobenius_right X := by
    apply ObjectProperty.hom_ext
    exact F.frobenius_right X.obj

/-- Restriction to a preserved full subcategory retains the original monad unit component. -/
@[simp]
theorem restrictTo_η_app_hom (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (X : P.FullSubcategory) :
    ((F.restrictTo P hP).η.app X).hom = F.η.app X.obj := rfl

/-- Restriction to a preserved full subcategory retains the original monad multiplication component. -/
@[simp]
theorem restrictTo_μ_app_hom (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (X : P.FullSubcategory) :
    ((F.restrictTo P hP).μ.app X).hom = F.μ.app X.obj := rfl

/-- Restriction to a preserved full subcategory retains the original comonad counit component. -/
@[simp]
theorem restrictTo_ε_app_hom (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (X : P.FullSubcategory) :
    ((F.restrictTo P hP).ε.app X).hom = F.ε.app X.obj := rfl

/-- Restriction to a preserved full subcategory retains the original comonad comultiplication component. -/
@[simp]
theorem restrictTo_δ_app_hom (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (X : P.FullSubcategory) :
    ((F.restrictTo P hP).δ.app X).hom = F.δ.app X.obj := rfl

/-- The **window** or **handle operator** of a Frobenius monad.  In the string-diagram
calculus this opens a strand by comultiplication and closes it again by multiplication.
It is a natural endomorphism of the shared endofunctor, uniform in the objects of `C`. -/
def window (F : FrobeniusMonad C) : F.toFunctor ⟶ F.toFunctor :=
  F.δ ≫ F.μ

@[simp]
theorem window_app (F : FrobeniusMonad C) (X : C) :
    F.window.app X = F.δ.app X ≫ F.μ.app X := rfl

@[simp]
theorem restrictTo_window_app_hom (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (X : P.FullSubcategory) :
    ((F.restrictTo P hP).window.app X).hom = F.window.app X.obj := rfl

/-- The Frobenius window is central for multiplication through the outer action. -/
theorem mul_window_outer (F : FrobeniusMonad C) (X : C) :
    F.μ.app X ≫ F.window.app X =
      F.window.app (F.obj X) ≫ F.μ.app X := by
  calc
    F.μ.app X ≫ F.window.app X =
        (F.μ.app X ≫ F.δ.app X) ≫ F.μ.app X := by
      rw [F.window_app]
      exact (Category.assoc _ _ _).symm
    _ = (F.δ.app (F.obj X) ≫ F.map (F.μ.app X)) ≫ F.μ.app X := by
      rw [F.frobenius_left]
    _ = F.δ.app (F.obj X) ≫
        (F.map (F.μ.app X) ≫ F.μ.app X) := Category.assoc _ _ _
    _ = F.δ.app (F.obj X) ≫
        (F.μ.app (F.obj X) ≫ F.μ.app X) := by
      exact congrArg (fun q ↦ F.δ.app (F.obj X) ≫ q) (F.assoc X)
    _ = (F.δ.app (F.obj X) ≫ F.μ.app (F.obj X)) ≫
        F.μ.app X := (Category.assoc _ _ _).symm
    _ = F.window.app (F.obj X) ≫ F.μ.app X := by
      rw [F.window_app]

/-- The Frobenius window is central for multiplication through the functorial action. -/
theorem mul_window_inner (F : FrobeniusMonad C) (X : C) :
    F.μ.app X ≫ F.window.app X =
      F.map (F.window.app X) ≫ F.μ.app X := by
  calc
    F.μ.app X ≫ F.window.app X =
        (F.μ.app X ≫ F.δ.app X) ≫ F.μ.app X := by
      rw [F.window_app]
      exact (Category.assoc _ _ _).symm
    _ = (F.map (F.δ.app X) ≫ F.μ.app (F.obj X)) ≫ F.μ.app X := by
      rw [F.frobenius_right]
    _ = F.map (F.δ.app X) ≫
        (F.μ.app (F.obj X) ≫ F.μ.app X) := Category.assoc _ _ _
    _ = F.map (F.δ.app X) ≫
        (F.map (F.μ.app X) ≫ F.μ.app X) := by
      exact congrArg (fun q ↦ F.map (F.δ.app X) ≫ q) (F.assoc X).symm
    _ = (F.map (F.δ.app X) ≫ F.map (F.μ.app X)) ≫
        F.μ.app X := (Category.assoc _ _ _).symm
    _ = F.map (F.δ.app X ≫ F.μ.app X) ≫ F.μ.app X := by
      exact congrArg (fun q ↦ q ≫ F.μ.app X)
        (F.map_comp (F.δ.app X) (F.μ.app X)).symm
    _ = F.map (F.window.app X) ≫ F.μ.app X := by
      rw [F.window_app]

/-- The Frobenius window is central for comultiplication through the outer coaction. -/
theorem window_comul_outer (F : FrobeniusMonad C) (X : C) :
    F.window.app X ≫ F.δ.app X =
      F.δ.app X ≫ F.window.app (F.obj X) := by
  calc
    F.window.app X ≫ F.δ.app X =
        F.δ.app X ≫ (F.μ.app X ≫ F.δ.app X) := by
      rw [F.window_app]
      exact Category.assoc _ _ _
    _ = F.δ.app X ≫
        (F.map (F.δ.app X) ≫ F.μ.app (F.obj X)) := by
      exact congrArg (fun q ↦ F.δ.app X ≫ q) (F.frobenius_right X)
    _ = (F.δ.app X ≫ F.map (F.δ.app X)) ≫
        F.μ.app (F.obj X) := (Category.assoc _ _ _).symm
    _ = (F.δ.app X ≫ F.δ.app (F.obj X)) ≫
        F.μ.app (F.obj X) := by
      exact congrArg (fun q ↦ q ≫ F.μ.app (F.obj X)) (F.coassoc X)
    _ = F.δ.app X ≫
        (F.δ.app (F.obj X) ≫ F.μ.app (F.obj X)) := Category.assoc _ _ _
    _ = F.δ.app X ≫ F.window.app (F.obj X) := by
      rw [F.window_app]

/-- The Frobenius window is central for comultiplication through the functorial coaction. -/
theorem window_comul_inner (F : FrobeniusMonad C) (X : C) :
    F.window.app X ≫ F.δ.app X =
      F.δ.app X ≫ F.map (F.window.app X) := by
  calc
    F.window.app X ≫ F.δ.app X =
        F.δ.app X ≫ (F.μ.app X ≫ F.δ.app X) := by
      rw [F.window_app]
      exact Category.assoc _ _ _
    _ = F.δ.app X ≫
        (F.δ.app (F.obj X) ≫ F.map (F.μ.app X)) := by
      exact congrArg (fun q ↦ F.δ.app X ≫ q) (F.frobenius_left X)
    _ = (F.δ.app X ≫ F.δ.app (F.obj X)) ≫
        F.map (F.μ.app X) := (Category.assoc _ _ _).symm
    _ = (F.δ.app X ≫ F.map (F.δ.app X)) ≫
        F.map (F.μ.app X) := by
      exact congrArg (fun q ↦ q ≫ F.map (F.μ.app X)) (F.coassoc X).symm
    _ = F.δ.app X ≫
        (F.map (F.δ.app X) ≫ F.map (F.μ.app X)) := Category.assoc _ _ _
    _ = F.δ.app X ≫ F.map (F.δ.app X ≫ F.μ.app X) := by
      exact congrArg (fun q ↦ F.δ.app X ≫ q)
        (F.map_comp (F.δ.app X) (F.μ.app X)).symm
    _ = F.δ.app X ≫ F.map (F.window.app X) := by
      rw [F.window_app]

/-- Centrality through the outer action also holds for an inverse window. -/
theorem mul_inv_window_outer (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] [IsIso (F.window.app (F.obj X))] :
    F.μ.app X ≫ inv (F.window.app X) =
      inv (F.window.app (F.obj X)) ≫ F.μ.app X := by
  apply (cancel_mono (F.window.app X)).1
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  symm
  rw [F.mul_window_outer]
  simp

/-- Centrality through the functorial action also holds for an inverse window. -/
theorem mul_inv_window_inner (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] :
    F.μ.app X ≫ inv (F.window.app X) =
      F.map (inv (F.window.app X)) ≫ F.μ.app X := by
  apply (cancel_mono (F.window.app X)).1
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  symm
  rw [F.mul_window_inner, ← Category.assoc, ← F.map_comp]
  simp

/-- Centrality through the outer coaction also holds for an inverse window. -/
@[reassoc]
theorem inv_window_comul_outer (F : FrobeniusMonad C) (X : C)
    [hX : IsIso (F.window.app X)] [hFX : IsIso (F.window.app (F.obj X))] :
    inv (F.window.app X) ≫ F.δ.app X =
      F.δ.app X ≫ inv (F.window.app (F.obj X)) := by
  apply (cancel_epi (F.window.app X)).1
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  rw [F.window_comul_outer]
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Centrality through the functorial coaction also holds for an inverse window. -/
@[reassoc]
theorem inv_window_comul_inner (F : FrobeniusMonad C) (X : C)
    [hX : IsIso (F.window.app X)] :
    inv (F.window.app X) ≫ F.δ.app X =
      F.δ.app X ≫ F.map (inv (F.window.app X)) := by
  apply (cancel_epi (F.window.app X)).1
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  rw [F.window_comul_inner]
  rw [Category.assoc, ← F.map_comp, IsIso.hom_inv_id, F.map_id]
  exact (Category.comp_id _).symm

/-- Repeated handle attachment.  This is the natural-number action generated by the window
endomorphism in the endomorphism monoid of the underlying endofunctor. -/
def windowPower (F : FrobeniusMonad C) (n : ℕ) : F.toFunctor ⟶ F.toFunctor :=
  End.asHom ((End.of F.window) ^ n)

@[simp]
theorem windowPower_zero (F : FrobeniusMonad C) :
    F.windowPower 0 = 𝟙 F.toFunctor := by
  simp [windowPower, End.one_asHom]

theorem windowPower_succ (F : FrobeniusMonad C) (n : ℕ) :
    F.windowPower (n + 1) = F.window ≫ F.windowPower n := by
  simp [windowPower, pow_succ, End.mul_asHom]

@[simp]
theorem windowPower_app_zero (F : FrobeniusMonad C) (X : C) :
    (F.windowPower 0).app X = 𝟙 (F.obj X) := by
  rw [windowPower_zero]
  rfl

theorem windowPower_app_succ (F : FrobeniusMonad C) (n : ℕ) (X : C) :
    (F.windowPower (n + 1)).app X =
      F.window.app X ≫ (F.windowPower n).app X := by
  rw [windowPower_succ]
  rfl

/-- Evaluation commutes with repeated handle attachment. -/
theorem windowPower_app (F : FrobeniusMonad C) (n : ℕ) (X : C) :
    (F.windowPower n).app X =
      End.asHom ((End.of (F.window.app X)) ^ n) := by
  induction n with
  | zero =>
      rw [windowPower_app_zero, pow_zero]
      rfl
  | succ n ih =>
      rw [windowPower_app_succ, ih, pow_succ, End.mul_asHom]

/-- Restriction to a preserved full subcategory commutes with repeated handle attachment. -/
@[simp]
theorem restrictTo_windowPower_app_hom (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (n : ℕ) (X : P.FullSubcategory) :
    (((F.restrictTo P hP).windowPower n).app X).hom =
      (F.windowPower n).app X.obj := by
  induction n with
  | zero =>
      rw [windowPower_app_zero, windowPower_app_zero]
      rfl
  | succ n ih =>
      rw [windowPower_app_succ, windowPower_app_succ]
      change F.window.app X.obj ≫
          (((F.restrictTo P hP).windowPower n).app X).hom =
        F.window.app X.obj ≫ (F.windowPower n).app X.obj
      exact congrArg (fun f ↦ F.window.app X.obj ≫ f) ih

/-! ## Laurent powers of an invertible window -/

/-- An invertible Frobenius window as an element of the automorphism group of the underlying
endofunctor. -/
noncomputable def windowAut (F : FrobeniusMonad C) [IsIso F.window] :
    Aut F.toFunctor :=
  Aut.of (asIso F.window)

@[simp]
theorem windowAut_hom (F : FrobeniusMonad C) [IsIso F.window] :
    F.windowAut.asIso.hom = F.window := rfl

/-- Integer powers of an invertible window.  This is the group-completed handle, or Laurent
genus, action associated to a Frobenius monad with invertible window. -/
noncomputable def windowZPower (F : FrobeniusMonad C) [IsIso F.window] (n : ℤ) :
    Aut F.toFunctor :=
  F.windowAut ^ n

@[simp]
theorem windowZPower_zero (F : FrobeniusMonad C) [IsIso F.window] :
    F.windowZPower 0 = 1 := by
  simp [windowZPower]

@[simp]
theorem windowZPower_one (F : FrobeniusMonad C) [IsIso F.window] :
    F.windowZPower 1 = F.windowAut := by
  simp [windowZPower]

/-- Integer addition composes Laurent window operators. -/
theorem windowZPower_add (F : FrobeniusMonad C) [IsIso F.window] (m n : ℤ) :
    F.windowZPower (m + n) = F.windowZPower m * F.windowZPower n := by
  exact zpow_add _ m n

/-- The nonnegative part of the Laurent action recovers ordinary repeated handle attachment. -/
theorem windowAut_pow_hom (F : FrobeniusMonad C) [IsIso F.window] (n : ℕ) :
    (F.windowAut ^ n).asIso.hom = F.windowPower n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [pow_succ, windowPower_succ, Aut.mul_asIso]
      exact congrArg (fun q ↦ F.window ≫ q) ih

@[simp]
theorem windowZPower_ofNat_hom (F : FrobeniusMonad C) [IsIso F.window] (n : ℕ) :
    (F.windowZPower (n : ℤ)).asIso.hom = F.windowPower n := by
  rw [windowZPower, zpow_natCast, windowAut_pow_hom]

@[simp]
theorem windowZPower_ofNat_hom_app (F : FrobeniusMonad C) [IsIso F.window]
    (n : ℕ) (X : C) :
    (F.windowZPower (n : ℤ)).asIso.hom.app X = (F.windowPower n).app X :=
  congrArg (fun α ↦ α.app X) (F.windowZPower_ofNat_hom n)

@[simp]
theorem windowZPower_negSucc_hom (F : FrobeniusMonad C) [IsIso F.window] (n : ℕ) :
    (F.windowZPower (.negSucc n)).asIso.hom =
      (F.windowAut ^ (n + 1)).asIso.inv := by
  rw [windowZPower, zpow_negSucc]
  rfl

@[simp]
theorem windowZPower_negSucc_hom_app (F : FrobeniusMonad C) [IsIso F.window]
    (n : ℕ) (X : C) :
    (F.windowZPower (.negSucc n)).asIso.hom.app X =
      (F.windowAut ^ (n + 1)).asIso.inv.app X :=
  congrArg (fun α ↦ α.app X) (F.windowZPower_negSucc_hom n)

/-- A special Frobenius monad is one whose handle/window is the identity.  Equivalently,
comultiplication is a section of multiplication. -/
structure Special (F : FrobeniusMonad C) : Prop where
  window_eq : F.window = 𝟙 F.toFunctor

namespace Special

@[simp]
theorem window_app {F : FrobeniusMonad C} (S : F.Special) (X : C) :
    F.window.app X = 𝟙 (F.obj X) := by
  simpa only [NatTrans.id_app] using congrArg (fun α ↦ α.app X) S.window_eq

/-- A special Frobenius monad is canonically separable, with comultiplication as the
separability section. -/
def separable {F : FrobeniusMonad C} (S : F.Special) : F.toMonad.Separable where
  section_ := F.δ
  section_mul X := by
    rw [← F.window_app]
    exact S.window_app X
  outer := F.frobenius_left
  inner := F.frobenius_right

/-- A special Frobenius monad is canonically coseparable, with multiplication as the
coseparability retraction. -/
def coseparable {F : FrobeniusMonad C} (S : F.Special) : F.toComonad.Coseparable where
  retraction_ := F.μ
  comul_retraction X := by
    rw [← F.window_app]
    exact S.window_app X
  outer := F.frobenius_left
  inner := F.frobenius_right

/-- Specialness is inherited by every full subcategory preserved by the Frobenius endofunctor. -/
theorem restrictTo {F : FrobeniusMonad C} (S : F.Special)
    (P : ObjectProperty C) (hP : ∀ X, P X → P (F.obj X)) :
    (F.restrictTo P hP).Special where
  window_eq := by
    ext X
    change F.window.app X.obj = 𝟙 (F.obj X.obj)
    exact S.window_app X.obj

end Special

/-- Separability is inherited by every full subcategory preserved by the Frobenius endofunctor. -/
def restrictSeparable {F : FrobeniusMonad C} (S : F.toMonad.Separable)
    (P : ObjectProperty C) (hP : ∀ X, P X → P (F.obj X)) :
    (F.restrictTo P hP).toMonad.Separable where
  section_ := (P.fullyFaithfulι.whiskeringRight _).preimage (Functor.whiskerLeft P.ι S.section_)
  section_mul X := by
    apply ObjectProperty.hom_ext
    exact S.section_mul X.obj
  outer X := by
    apply ObjectProperty.hom_ext
    exact S.outer X.obj
  inner X := by
    apply ObjectProperty.hom_ext
    exact S.inner X.obj

@[simp]
theorem restrictTo_section_app_hom {F : FrobeniusMonad C} (S : F.toMonad.Separable)
    (P : ObjectProperty C) (hP : ∀ X, P X → P (F.obj X))
    (X : P.FullSubcategory) :
    ((restrictSeparable S P hP).section_.app X).hom = S.section_.app X.obj := rfl

/-- Coseparability is inherited by every full subcategory preserved by the Frobenius
endofunctor. -/
def restrictCoseparable {F : FrobeniusMonad C} (S : F.toComonad.Coseparable)
    (P : ObjectProperty C) (hP : ∀ X, P X → P (F.obj X)) :
    (F.restrictTo P hP).toComonad.Coseparable where
  retraction_ :=
    (P.fullyFaithfulι.whiskeringRight _).preimage (Functor.whiskerLeft P.ι S.retraction_)
  comul_retraction X := by
    apply ObjectProperty.hom_ext
    exact S.comul_retraction X.obj
  outer X := by
    apply ObjectProperty.hom_ext
    exact S.outer X.obj
  inner X := by
    apply ObjectProperty.hom_ext
    exact S.inner X.obj

@[simp]
theorem restrictTo_retraction_app_hom {F : FrobeniusMonad C} (S : F.toComonad.Coseparable)
    (P : ObjectProperty C) (hP : ∀ X, P X → P (F.obj X))
    (X : P.FullSubcategory) :
    ((restrictCoseparable S P hP).retraction_.app X).hom = S.retraction_.app X.obj := rfl

/-- When the handle is invertible at `X`, rescale comultiplication there by its inverse.  This is
the canonical local normalization of a Frobenius structure away from its window discriminant. -/
noncomputable def normalizedComultiplicationApp (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] :
    F.obj X ⟶ F.obj (F.obj X) :=
  inv (F.window.app X) ≫ F.δ.app X

/-- Window normalization makes comultiplication a section of monad multiplication.  Together with
the two regular-action compatibility theorems below, this is the usual passage from an
invertible-window Frobenius algebra to a separable one. -/
@[reassoc]
theorem normalizedComultiplicationApp_mul (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] :
    F.normalizedComultiplicationApp X ≫ F.μ.app X = 𝟙 (F.obj X) := by
  rw [normalizedComultiplicationApp]
  calc
    (inv (F.window.app X) ≫ F.δ.app X) ≫ F.μ.app X =
        inv (F.window.app X) ≫ (F.δ.app X ≫ F.μ.app X) :=
      Category.assoc _ _ _
    _ = inv (F.window.app X) ≫ F.window.app X := by
      exact congrArg (fun q ↦ inv (F.window.app X) ≫ q) (F.window_app X).symm
    _ = 𝟙 (F.obj X) := by simp

/-- The multiplication of a Frobenius monad is pointwise split epic wherever its window is
invertible. -/
noncomputable def multiplicationSplitEpiApp (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] : SplitEpi (F.μ.app X) where
  section_ := F.normalizedComultiplicationApp X
  id := F.normalizedComultiplicationApp_mul X

/-- The normalized comultiplication is linear for the outer regular monad action. -/
theorem normalizedComultiplicationApp_outer (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] [IsIso (F.window.app (F.obj X))] :
    F.μ.app X ≫ F.normalizedComultiplicationApp X =
      F.normalizedComultiplicationApp (F.obj X) ≫ F.map (F.μ.app X) := by
  simp only [normalizedComultiplicationApp]
  rw [← Category.assoc, F.mul_inv_window_outer]
  let a := inv (F.window.app (F.obj X))
  change (a ≫ F.μ.app X) ≫ F.δ.app X =
    (a ≫ F.δ.app (F.obj X)) ≫ F.map (F.μ.app X)
  exact (Category.assoc a (F.μ.app X) (F.δ.app X)).trans <|
    (congrArg (fun q ↦ a ≫ q) (F.frobenius_left X)).trans <|
      (Category.assoc a (F.δ.app (F.obj X)) (F.map (F.μ.app X))).symm

/-- The normalized comultiplication is linear for the inner regular monad action. -/
theorem normalizedComultiplicationApp_inner (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] :
    F.μ.app X ≫ F.normalizedComultiplicationApp X =
      F.map (F.normalizedComultiplicationApp X) ≫ F.μ.app (F.obj X) := by
  simp only [normalizedComultiplicationApp]
  rw [← Category.assoc, F.mul_inv_window_inner]
  let a := F.map (inv (F.window.app X))
  change (a ≫ F.μ.app X) ≫ F.δ.app X =
    F.map (inv (F.window.app X) ≫ F.δ.app X) ≫ F.μ.app (F.obj X)
  exact (Category.assoc a (F.μ.app X) (F.δ.app X)).trans <|
    (congrArg (fun q ↦ a ≫ q) (F.frobenius_right X)).trans <|
      (Category.assoc a (F.map (F.δ.app X)) (F.μ.app (F.obj X))).symm.trans <|
        congrArg (fun q ↦ q ≫ F.μ.app (F.obj X))
          (F.map_comp (inv (F.window.app X)) (F.δ.app X)).symm

/-- If the window is naturally invertible, inverse-window normalization is itself a natural
transformation. -/
noncomputable def normalizedComultiplication (F : FrobeniusMonad C) [IsIso F.window] :
    F.toFunctor ⟶ F.toFunctor ⋙ F.toFunctor :=
  inv F.window ≫ F.δ

@[simp]
theorem normalizedComultiplication_app (F : FrobeniusMonad C) [IsIso F.window] (X : C) :
    F.normalizedComultiplication.app X = F.normalizedComultiplicationApp X := by
  simp only [normalizedComultiplication, normalizedComultiplicationApp, NatTrans.comp_app,
    NatIso.isIso_inv_app]

/-- An invertible Frobenius window canonically makes the underlying monad separable. -/
noncomputable def separableOfWindowIsIso (F : FrobeniusMonad C) [IsIso F.window] :
    F.toMonad.Separable where
  section_ := F.normalizedComultiplication
  section_mul X := by
    simpa only [normalizedComultiplication_app] using
      F.normalizedComultiplicationApp_mul X
  outer X := by
    simpa only [normalizedComultiplication_app] using
      F.normalizedComultiplicationApp_outer X
  inner X := by
    simpa only [normalizedComultiplication_app] using
      F.normalizedComultiplicationApp_inner X

/-- When the handle is invertible at `X`, normalize multiplication by the inverse window. -/
noncomputable def normalizedMultiplicationApp (F : FrobeniusMonad C) (X : C)
    [IsIso (F.window.app X)] :
    F.obj (F.obj X) ⟶ F.obj X :=
  F.μ.app X ≫ inv (F.window.app X)

/-- Window normalization makes multiplication a retraction of comonad comultiplication. -/
@[reassoc]
theorem comul_normalizedMultiplicationApp (F : FrobeniusMonad C) (X : C)
    [hX : IsIso (F.window.app X)] :
    F.δ.app X ≫ F.normalizedMultiplicationApp X = 𝟙 (F.obj X) := by
  rw [normalizedMultiplicationApp]
  let w := @asIso C _ _ _ (F.window.app X) hX
  change F.δ.app X ≫ (F.μ.app X ≫ w.inv) = 𝟙 (F.obj X)
  calc
    F.δ.app X ≫ (F.μ.app X ≫ w.inv) =
        (F.δ.app X ≫ F.μ.app X) ≫ w.inv :=
      (Category.assoc _ _ _).symm
    _ = w.hom ≫ w.inv :=
      congrArg (fun f ↦ f ≫ w.inv) (F.window_app X).symm
    _ = 𝟙 (F.obj X) := w.hom_inv_id

/-- The normalized multiplication is colinear for the outer regular comonad coaction. -/
theorem normalizedMultiplicationApp_outer (F : FrobeniusMonad C) (X : C)
    [hX : IsIso (F.window.app X)] :
    F.normalizedMultiplicationApp X ≫ F.δ.app X =
      F.δ.app (F.obj X) ≫ F.map (F.normalizedMultiplicationApp X) := by
  dsimp only [normalizedMultiplicationApp]
  rw [Category.assoc, F.inv_window_comul_inner, ← Category.assoc,
    F.frobenius_left, Category.assoc, ← F.map_comp]

/-- The normalized multiplication is colinear for the inner regular comonad coaction. -/
theorem normalizedMultiplicationApp_inner (F : FrobeniusMonad C) (X : C)
    [hX : IsIso (F.window.app X)] [hFX : IsIso (F.window.app (F.obj X))] :
    F.normalizedMultiplicationApp X ≫ F.δ.app X =
      F.map (F.δ.app X) ≫ F.normalizedMultiplicationApp (F.obj X) := by
  dsimp only [normalizedMultiplicationApp]
  rw [Category.assoc, F.inv_window_comul_outer, ← Category.assoc,
    F.frobenius_right, Category.assoc]

/-- If the window is naturally invertible, normalized multiplication is a natural retraction of
comultiplication. -/
noncomputable def normalizedMultiplication (F : FrobeniusMonad C) [IsIso F.window] :
    F.toFunctor ⋙ F.toFunctor ⟶ F.toFunctor :=
  F.μ ≫ inv F.window

@[simp]
theorem normalizedMultiplication_app (F : FrobeniusMonad C) [IsIso F.window] (X : C) :
    F.normalizedMultiplication.app X = F.normalizedMultiplicationApp X := by
  simp only [normalizedMultiplication, normalizedMultiplicationApp, NatTrans.comp_app,
    NatIso.isIso_inv_app]

/-- An invertible Frobenius window canonically makes the underlying comonad coseparable. -/
noncomputable def coseparableOfWindowIsIso (F : FrobeniusMonad C) [IsIso F.window] :
    F.toComonad.Coseparable where
  retraction_ := F.normalizedMultiplication
  comul_retraction X := by
    simpa only [toComonad, normalizedMultiplication_app] using
      F.comul_normalizedMultiplicationApp X
  outer X := by
    simpa only [toComonad, normalizedMultiplication_app] using
      F.normalizedMultiplicationApp_outer X
  inner X := by
    simpa only [toComonad, normalizedMultiplication_app] using
      F.normalizedMultiplicationApp_inner X

/-- The natural transformation `F.window ≫ F.ε`, defined for every Frobenius monad `F`.
Its counit laws with inverse-window normalized comultiplication use an invertible window. -/
noncomputable def normalizedCounit (F : FrobeniusMonad C) :
    F.toFunctor ⟶ 𝟭 C :=
  F.window ≫ F.ε

@[simp]
theorem normalizedCounit_app (F : FrobeniusMonad C) (X : C) :
    F.normalizedCounit.app X = F.window.app X ≫ F.ε.app X := rfl

/-- For an invertible window, inverse-window normalized comultiplication remains
coassociative. -/
theorem normalizedComultiplication_coassoc (F : FrobeniusMonad C) [IsIso F.window]
    (X : C) :
    F.normalizedComultiplication.app X ≫
        F.map (F.normalizedComultiplication.app X) =
      F.normalizedComultiplication.app X ≫
        F.normalizedComultiplication.app (F.obj X) := by
  simp only [normalizedComultiplication_app, normalizedComultiplicationApp,
    F.map_comp, Category.assoc]
  rw [← F.inv_window_comul_inner_assoc, ← F.inv_window_comul_outer_assoc, F.coassoc]

/-- For an invertible window, the normalized counit is a left counit for normalized
comultiplication. -/
theorem normalizedComultiplication_left_counit (F : FrobeniusMonad C) [IsIso F.window]
    (X : C) :
    F.normalizedComultiplication.app X ≫
        F.normalizedCounit.app (F.obj X) = 𝟙 (F.obj X) := by
  simp only [normalizedComultiplication_app, normalizedComultiplicationApp,
    normalizedCounit_app]
  rw [F.inv_window_comul_outer]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  exact F.left_counit X

/-- For an invertible window, the normalized counit is a right counit for normalized
comultiplication. -/
theorem normalizedComultiplication_right_counit (F : FrobeniusMonad C) [IsIso F.window]
    (X : C) :
    F.normalizedComultiplication.app X ≫
        F.map (F.normalizedCounit.app X) = 𝟙 (F.obj X) := by
  simp only [normalizedComultiplication_app, normalizedComultiplicationApp,
    normalizedCounit_app, F.map_comp]
  rw [F.inv_window_comul_inner]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, IsIso.inv_hom_id, F.map_id, Category.id_comp]
  exact F.right_counit X

/-- Normalize an invertible-window Frobenius monad to a special Frobenius monad.  The monad
structure is unchanged; comultiplication is rescaled by the inverse window and the counit by the
window. -/
noncomputable def normalizedFrobeniusMonad (F : FrobeniusMonad C) [IsIso F.window] :
    FrobeniusMonad C where
  toFunctor := F.toFunctor
  η := F.η
  μ := F.μ
  assoc := F.assoc
  left_unit := F.left_unit
  right_unit := F.right_unit
  ε := F.normalizedCounit
  δ := F.normalizedComultiplication
  coassoc := F.normalizedComultiplication_coassoc
  left_counit := F.normalizedComultiplication_left_counit
  right_counit := F.normalizedComultiplication_right_counit
  frobenius_left X := by
    simpa only [normalizedComultiplication_app] using
      F.normalizedComultiplicationApp_outer X
  frobenius_right X := by
    simpa only [normalizedComultiplication_app] using
      F.normalizedComultiplicationApp_inner X

@[simp]
theorem normalizedFrobeniusMonad_window_app (F : FrobeniusMonad C) [IsIso F.window]
    (X : C) :
    F.normalizedFrobeniusMonad.window.app X = 𝟙 (F.obj X) := by
  change F.normalizedComultiplication.app X ≫ F.μ.app X = 𝟙 (F.obj X)
  simpa only [normalizedComultiplication_app] using
    F.normalizedComultiplicationApp_mul X

/-- The window of the normalized Frobenius monad is the identity natural transformation. -/
@[simp]
theorem normalizedFrobeniusMonad_window (F : FrobeniusMonad C) [IsIso F.window] :
    F.normalizedFrobeniusMonad.window =
      𝟙 F.normalizedFrobeniusMonad.toFunctor := by
  ext X
  exact F.normalizedFrobeniusMonad_window_app X

/-- Inverse-window normalization canonically produces a special Frobenius monad. -/
theorem normalizedFrobeniusMonadSpecial
    (F : FrobeniusMonad C) [IsIso F.window] :
    F.normalizedFrobeniusMonad.Special where
  window_eq := F.normalizedFrobeniusMonad_window

noncomputable instance normalizedFrobeniusMonad_window_isIso
    (F : FrobeniusMonad C) [IsIso F.window] :
    IsIso F.normalizedFrobeniusMonad.window := by
  refine ⟨⟨𝟙 _, ?_, ?_⟩⟩
  · rw [F.normalizedFrobeniusMonad_window]
    simp
  · rw [F.normalizedFrobeniusMonad_window]
    simp

end FrobeniusMonad

variable {C}

namespace Monad.Separable

variable {F : Monad C}

/-- For separability data `S : F.Separable`, the canonical algebra-linear section of an
Eilenberg--Moore action exhibits the algebra as a retract of the free algebra on its carrier. -/
noncomputable def algebraSection (S : F.Separable) (A : Monad.Algebra F) :
    A ⟶ F.free.obj A.A where
  f := F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a
  h := by
    change F.map (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) ≫
        F.μ.app A.A =
      A.a ≫ (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a)
    have hμ : F.map (F.map A.a) ≫ F.μ.app A.A =
        F.μ.app (F.obj A.A) ≫ F.map A.a := by
      have h := F.μ.naturality A.a
      change F.map (F.map A.a) ≫ F.μ.app A.A =
        F.μ.app (F.obj A.A) ≫ F.map A.a at h
      exact h
    have hleft :
        F.map (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) ≫
            F.μ.app A.A =
          S.section_.app A.A ≫ F.map A.a := by
      calc
        F.map (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) ≫
            F.μ.app A.A =
          F.map (F.η.app A.A) ≫ F.map (S.section_.app A.A) ≫
            F.map (F.map A.a) ≫ F.μ.app A.A := by
              simp only [F.map_comp, Category.assoc]
        _ = F.map (F.η.app A.A) ≫ F.map (S.section_.app A.A) ≫
            (F.μ.app (F.obj A.A) ≫ F.map A.a) := by
              exact congrArg
                (fun q ↦ F.map (F.η.app A.A) ≫
                  F.map (S.section_.app A.A) ≫ q) hμ
        _ = F.map (F.η.app A.A) ≫
            (F.map (S.section_.app A.A) ≫ F.μ.app (F.obj A.A)) ≫
              F.map A.a := by simp only [Category.assoc]
        _ = F.map (F.η.app A.A) ≫
            (F.μ.app A.A ≫ S.section_.app A.A) ≫ F.map A.a := by
              exact congrArg
                (fun q ↦ F.map (F.η.app A.A) ≫ q ≫ F.map A.a)
                (S.inner A.A).symm
        _ = (F.map (F.η.app A.A) ≫ F.μ.app A.A) ≫
            S.section_.app A.A ≫ F.map A.a := by simp only [Category.assoc]
        _ = S.section_.app A.A ≫ F.map A.a := by
              exact congrArg
                (fun q ↦ q ≫ S.section_.app A.A ≫ F.map A.a)
                (F.right_unit A.A) |>.trans (by simp)
    have hη : A.a ≫ F.η.app A.A =
        F.η.app (F.obj A.A) ≫ F.map A.a := by
      simpa only [Functor.id_obj, Functor.id_map] using
        F.η.naturality A.a
    have hsection :
        F.map A.a ≫ S.section_.app A.A ≫ F.map A.a =
          S.section_.app (F.obj A.A) ≫ F.map (F.map A.a) ≫ F.map A.a := by
      simpa only [Functor.comp_obj, Functor.comp_map,
        Category.assoc] using
        S.section_.naturality_assoc A.a (F.map A.a)
    have hassoc : F.map (F.map A.a) ≫ F.map A.a =
        F.map (F.μ.app A.A) ≫ F.map A.a := by
      have h := congrArg F.map A.assoc.symm
      change F.map (F.map A.a ≫ A.a) =
        F.map (F.μ.app A.A ≫ A.a) at h
      simpa only [F.map_comp] using h
    have hright :
        A.a ≫ (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) =
          S.section_.app A.A ≫ F.map A.a := by
      have hpre :
          A.a ≫ (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) =
            (F.η.app (F.obj A.A) ≫ F.μ.app A.A) ≫
              S.section_.app A.A ≫ F.map A.a := by
        calc
        A.a ≫ (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) =
          (A.a ≫ F.η.app A.A) ≫ S.section_.app A.A ≫ F.map A.a := by
            simp only [Category.assoc]
        _ = (F.η.app (F.obj A.A) ≫ F.map A.a) ≫
            S.section_.app A.A ≫ F.map A.a := by
              exact congrArg
                (fun q ↦ q ≫ S.section_.app A.A ≫ F.map A.a) hη
        _ = F.η.app (F.obj A.A) ≫ (F.map A.a ≫ S.section_.app A.A) ≫
            F.map A.a := by simp only [Category.assoc]
        _ = F.η.app (F.obj A.A) ≫
            (S.section_.app (F.obj A.A) ≫ F.map (F.map A.a)) ≫
              F.map A.a := by
                simpa only [Category.assoc] using
                  congrArg (fun q ↦ F.η.app (F.obj A.A) ≫ q) hsection
        _ = F.η.app (F.obj A.A) ≫ S.section_.app (F.obj A.A) ≫
            F.map (F.map A.a) ≫ F.map A.a := by simp only [Category.assoc]
        _ = F.η.app (F.obj A.A) ≫ S.section_.app (F.obj A.A) ≫
            F.map (F.μ.app A.A) ≫ F.map A.a := by
              exact congrArg
                (fun q ↦ F.η.app (F.obj A.A) ≫
                  S.section_.app (F.obj A.A) ≫ q) hassoc
        _ = F.η.app (F.obj A.A) ≫
            (S.section_.app (F.obj A.A) ≫ F.map (F.μ.app A.A)) ≫
              F.map A.a := by simp only [Category.assoc]
        _ = F.η.app (F.obj A.A) ≫
            (F.μ.app A.A ≫ S.section_.app A.A) ≫ F.map A.a := by
              exact congrArg
                (fun q ↦ F.η.app (F.obj A.A) ≫ q ≫ F.map A.a)
                (S.outer A.A).symm
        _ = (F.η.app (F.obj A.A) ≫ F.μ.app A.A) ≫
            S.section_.app A.A ≫ F.map A.a := by simp only [Category.assoc]
      exact hpre.trans <| by
        rw [F.left_unit]
        exact Category.id_comp _
    exact hleft.trans hright.symm

@[simp]
theorem algebraSection_f (S : F.Separable) (A : Monad.Algebra F) :
    (S.algebraSection A).f =
      F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a := rfl

/-- For `S : F.Separable`, the algebra-linear map to the free algebra is a section of
the algebra action. -/
@[reassoc]
theorem algebraSection_action (S : F.Separable) (A : Monad.Algebra F) :
    (S.algebraSection A).f ≫ A.a = 𝟙 A.A := by
  rw [algebraSection_f]
  have hassoc : F.map A.a ≫ A.a = F.μ.app A.A ≫ A.a := A.assoc.symm
  calc
    (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) ≫ A.a =
        F.η.app A.A ≫ S.section_.app A.A ≫ (F.map A.a ≫ A.a) := by
      simp only [Category.assoc]
    _ = F.η.app A.A ≫ S.section_.app A.A ≫ (F.μ.app A.A ≫ A.a) := by
      exact congrArg (fun q ↦ F.η.app A.A ≫ S.section_.app A.A ≫ q) hassoc
    _ = F.η.app A.A ≫ (S.section_.app A.A ≫ F.μ.app A.A) ≫ A.a := by
      simp only [Category.assoc]
    _ = F.η.app A.A ≫ A.a := by
      exact congrArg (fun q ↦ F.η.app A.A ≫ q ≫ A.a)
        (S.section_mul A.A) |>.trans (by simp)
    _ = 𝟙 A.A := A.unit

/-- Given `S : F.Separable`, every Eilenberg--Moore algebra is a retract of the free
algebra on its underlying carrier. -/
noncomputable def algebraActionSplitEpi (S : F.Separable)
    (A : Monad.Algebra F) :
    SplitEpi (F.adj.counit.app A) where
  section_ := S.algebraSection A
  id := by
    apply Monad.Algebra.Hom.ext
    simpa only [Monad.Algebra.comp_f, Monad.Algebra.id_f, Monad.adj_counit,
      Functor.id_obj] using S.algebraSection_action A

/-- For a fixed `S : F.Separable`, the algebra-linear sections are natural in
Eilenberg--Moore algebra morphisms. -/
theorem algebraSection_naturality (S : F.Separable)
    {A B : Monad.Algebra F} (f : A ⟶ B) :
    S.algebraSection A ≫ F.free.map f.f =
      f ≫ S.algebraSection B := by
  apply Monad.Algebra.Hom.ext
  change (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) ≫ F.map f.f =
    f.f ≫ (F.η.app B.A ≫ S.section_.app B.A ≫ F.map B.a)
  have haction : F.map A.a ≫ F.map f.f =
      F.map (F.map f.f) ≫ F.map B.a := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map f.h.symm
  have hη : f.f ≫ F.η.app B.A = F.η.app A.A ≫ F.map f.f := by
    simpa only [Functor.id_map] using F.η.naturality f.f
  have hsection : F.map f.f ≫ S.section_.app B.A =
      S.section_.app A.A ≫ F.map (F.map f.f) := by
    simpa only [Functor.comp_map] using S.section_.naturality f.f
  calc
    (F.η.app A.A ≫ S.section_.app A.A ≫ F.map A.a) ≫ F.map f.f =
        F.η.app A.A ≫ S.section_.app A.A ≫
          (F.map A.a ≫ F.map f.f) := by simp only [Category.assoc]
    _ = F.η.app A.A ≫ S.section_.app A.A ≫
        (F.map (F.map f.f) ≫ F.map B.a) := by
      exact congrArg (fun q ↦ F.η.app A.A ≫ S.section_.app A.A ≫ q) haction
    _ = F.η.app A.A ≫
        (S.section_.app A.A ≫ F.map (F.map f.f)) ≫ F.map B.a := by
      simp only [Category.assoc]
    _ = F.η.app A.A ≫ (F.map f.f ≫ S.section_.app B.A) ≫ F.map B.a := by
      exact congrArg (fun q ↦ F.η.app A.A ≫ q ≫ F.map B.a) hsection.symm
    _ = (F.η.app A.A ≫ F.map f.f) ≫ S.section_.app B.A ≫ F.map B.a := by
      simp only [Category.assoc]
    _ = (f.f ≫ F.η.app B.A) ≫ S.section_.app B.A ≫ F.map B.a := by
      exact congrArg (fun q ↦ q ≫ S.section_.app B.A ≫ F.map B.a) hη.symm
    _ = f.f ≫ (F.η.app B.A ≫ S.section_.app B.A ≫ F.map B.a) := by
      simp only [Category.assoc]

/-- Given `S : F.Separable`, its sections assemble to a natural transformation from
each algebra to the free algebra on its carrier. -/
noncomputable def algebraSectionNatTrans (S : F.Separable) :
    𝟭 (Monad.Algebra F) ⟶ F.forget ⋙ F.free where
  app := S.algebraSection
  naturality := fun _ _ f ↦ (S.algebraSection_naturality f).symm

/-- Given `S : F.Separable`, every Eilenberg--Moore algebra is naturally a retract of
the free algebra on its carrier. -/
@[reassoc]
theorem algebraSectionNatTrans_action (S : F.Separable) :
    S.algebraSectionNatTrans ≫ F.adj.counit =
      𝟙 (𝟭 (Monad.Algebra F)) := by
  ext A
  simpa only [NatTrans.comp_app, NatTrans.id_app, algebraSectionNatTrans,
    Monad.Algebra.comp_f, Monad.Algebra.id_f, Monad.adj_counit, Functor.id_obj] using
    S.algebraSection_action A

/-- Given `S : F.Separable`, the free-algebra action, namely the Eilenberg--Moore
adjunction counit, is split epic as a natural transformation. -/
noncomputable def algebraActionNatSplitEpi (S : F.Separable) :
    SplitEpi (F.adj.counit) where
  section_ := S.algebraSectionNatTrans
  id := S.algebraSectionNatTrans_action

/-- For `S : F.Separable`, the canonical idempotent on the free algebra whose splitting
object is `A`. -/
noncomputable def algebraProjector (S : F.Separable)
    (A : Monad.Algebra F) :
    F.free.obj A.A ⟶ F.free.obj A.A :=
  F.adj.counit.app A ≫ S.algebraSection A

@[simp]
theorem algebraProjector_f (S : F.Separable)
    (A : Monad.Algebra F) :
    (S.algebraProjector A).f = A.a ≫ (S.algebraSection A).f := by
  simp only [algebraProjector, Monad.Algebra.comp_f, Monad.adj_counit]

/-- For `S : F.Separable`, the free-algebra projector defined by its splitting is
idempotent. -/
theorem algebraProjector_idempotent (S : F.Separable)
    (A : Monad.Algebra F) :
    S.algebraProjector A ≫ S.algebraProjector A = S.algebraProjector A := by
  apply Monad.Algebra.Hom.ext
  simp only [Monad.Algebra.comp_f, algebraProjector_f]
  rw [Category.assoc]
  slice_lhs 2 3 => exact S.algebraSection_action A
  simp only [Category.id_comp]

/-- For a fixed `S : F.Separable`, the free-algebra projectors assemble naturally over
the Eilenberg--Moore category. -/
noncomputable def algebraProjectorNatTrans (S : F.Separable) :
    F.forget ⋙ F.free ⟶
      F.forget ⋙ F.free :=
  F.adj.counit ≫ S.algebraSectionNatTrans

@[simp]
theorem algebraProjectorNatTrans_app (S : F.Separable)
    (A : Monad.Algebra F) :
    S.algebraProjectorNatTrans.app A = S.algebraProjector A := rfl

/-- For `S : F.Separable`, the resulting natural free-algebra projector is idempotent. -/
theorem algebraProjectorNatTrans_idempotent (S : F.Separable) :
    S.algebraProjectorNatTrans ≫ S.algebraProjectorNatTrans =
      S.algebraProjectorNatTrans := by
  ext A
  exact congrArg (fun f ↦ f.f) (S.algebraProjector_idempotent A)

end Monad.Separable

namespace Comonad.Coseparable

variable {F : Comonad C}

/-- For coseparability data `S : F.Coseparable`, the canonical coalgebra-linear
retraction from the cofree coalgebra exhibits the coalgebra as a retract of the cofree coalgebra
on its carrier. -/
noncomputable def coalgebraRetraction (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    F.cofree.obj A.A ⟶ A where
  f := F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A
  h := by
    change F.δ.app A.A ≫
        F.map (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) =
      (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) ≫ A.a
    have hdelta :
        F.δ.app A.A ≫ F.map (F.map A.a) =
          F.map A.a ≫ F.δ.app (F.obj A.A) := by
      simpa only [Functor.comp_obj, Functor.comp_map] using
        (F.δ.naturality A.a).symm
    have hretraction :
        S.retraction_.app A.A ≫ F.map A.a =
          F.map (F.map A.a) ≫ S.retraction_.app (F.obj A.A) := by
      simpa only [Functor.comp_obj, Functor.comp_map] using
        (S.retraction_.naturality A.a).symm
    have hcoassoc :
        F.map A.a ≫ F.map (F.map A.a) =
          F.map A.a ≫ F.map (F.δ.app A.A) := by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map A.coassoc.symm
    have hcounit :
        F.ε.app A.A ≫ A.a = F.map A.a ≫ F.ε.app (F.obj A.A) := by
      simpa only [Functor.id_obj, Functor.id_map] using
        (F.ε.naturality A.a).symm
    have hleft :
        F.δ.app A.A ≫
            F.map (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) =
          F.map A.a ≫ S.retraction_.app A.A := by
      calc
        F.δ.app A.A ≫
            F.map (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) =
          F.δ.app A.A ≫ F.map (F.map A.a) ≫
            F.map (S.retraction_.app A.A) ≫ F.map (F.ε.app A.A) := by
              simp only [F.map_comp]
        _ = (F.map A.a ≫ F.δ.app (F.obj A.A)) ≫
            F.map (S.retraction_.app A.A) ≫ F.map (F.ε.app A.A) := by
              simpa only [Category.assoc] using (reassoc_of% hdelta)
                (F.map (S.retraction_.app A.A) ≫ F.map (F.ε.app A.A))
        _ = F.map A.a ≫
            (F.δ.app (F.obj A.A) ≫ F.map (S.retraction_.app A.A)) ≫
              F.map (F.ε.app A.A) := by simp only [Category.assoc]
        _ = F.map A.a ≫
            (S.retraction_.app A.A ≫ F.δ.app A.A) ≫
              F.map (F.ε.app A.A) := by
                exact congrArg
                  (fun f ↦ F.map A.a ≫ f ≫ F.map (F.ε.app A.A))
                  (S.outer A.A).symm
        _ = F.map A.a ≫ S.retraction_.app A.A ≫
            (F.δ.app A.A ≫ F.map (F.ε.app A.A)) := by
              simp only [Category.assoc]
        _ = (F.map A.a ≫ S.retraction_.app A.A :
              F.obj A.A ⟶ F.obj A.A) := by
              exact congrArg
                (fun f ↦ F.map A.a ≫ S.retraction_.app A.A ≫ f)
                (F.right_counit A.A) |>.trans (by simp)
    have hright_pre :
        (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) ≫ A.a =
          F.map A.a ≫ S.retraction_.app A.A ≫
            (F.δ.app A.A ≫ F.ε.app (F.obj A.A)) := by
      calc
        (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) ≫ A.a =
          F.map A.a ≫ S.retraction_.app A.A ≫
            (F.ε.app A.A ≫ A.a) := by simp only [Category.assoc]
        _ = F.map A.a ≫ S.retraction_.app A.A ≫
            (F.map A.a ≫ F.ε.app (F.obj A.A)) := by
              exact congrArg
                (fun f ↦ F.map A.a ≫ S.retraction_.app A.A ≫ f) hcounit
        _ = F.map A.a ≫
            (S.retraction_.app A.A ≫ F.map A.a) ≫
              F.ε.app (F.obj A.A) := by simp only [Category.assoc]
        _ = F.map A.a ≫
            (F.map (F.map A.a) ≫ S.retraction_.app (F.obj A.A)) ≫
              F.ε.app (F.obj A.A) := by
                exact congrArg
                  (fun f ↦ F.map A.a ≫ f ≫ F.ε.app (F.obj A.A))
                  hretraction
        _ = (F.map A.a ≫ F.map (F.map A.a)) ≫
            S.retraction_.app (F.obj A.A) ≫ F.ε.app (F.obj A.A) := by
              simp only [Category.assoc]
        _ = (F.map A.a ≫ F.map (F.δ.app A.A)) ≫
            S.retraction_.app (F.obj A.A) ≫ F.ε.app (F.obj A.A) := by
              exact congrArg
                (fun f ↦ f ≫ S.retraction_.app (F.obj A.A) ≫
                  F.ε.app (F.obj A.A)) hcoassoc
        _ = F.map A.a ≫
            (F.map (F.δ.app A.A) ≫ S.retraction_.app (F.obj A.A)) ≫
              F.ε.app (F.obj A.A) := by simp only [Category.assoc]
        _ = F.map A.a ≫
            (S.retraction_.app A.A ≫ F.δ.app A.A) ≫
              F.ε.app (F.obj A.A) := by
                exact congrArg
                  (fun f ↦ F.map A.a ≫ f ≫ F.ε.app (F.obj A.A))
                  (S.inner A.A).symm
        _ = F.map A.a ≫ S.retraction_.app A.A ≫
            (F.δ.app A.A ≫ F.ε.app (F.obj A.A)) := by
              simp only [Category.assoc]
    have hright_counit :
        F.map A.a ≫ S.retraction_.app A.A ≫
            (F.δ.app A.A ≫ F.ε.app (F.obj A.A)) =
          (F.map A.a ≫ S.retraction_.app A.A :
            F.obj A.A ⟶ F.obj A.A) := by
      rw [← Category.assoc, F.left_counit]
      exact Category.comp_id _
    have hright :
        (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) ≫ A.a =
          F.map A.a ≫ S.retraction_.app A.A :=
      hright_pre.trans hright_counit
    exact hleft.trans hright.symm

@[simp]
theorem coalgebraRetraction_f (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    (S.coalgebraRetraction A).f =
      F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A := rfl

/-- For `S : F.Coseparable`, the coalgebra-linear map from the cofree coalgebra
retracts the coalgebra coaction. -/
@[reassoc]
theorem coaction_coalgebraRetraction (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    A.a ≫ (S.coalgebraRetraction A).f = 𝟙 A.A := by
  rw [coalgebraRetraction_f]
  calc
    A.a ≫ (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) =
        (A.a ≫ F.map A.a) ≫ S.retraction_.app A.A ≫ F.ε.app A.A := by
      simp only [Category.assoc]
    _ = (A.a ≫ F.δ.app A.A) ≫
        S.retraction_.app A.A ≫ F.ε.app A.A := by
      exact congrArg
        (fun f ↦ f ≫ S.retraction_.app A.A ≫ F.ε.app A.A) A.coassoc.symm
    _ = A.a ≫ (F.δ.app A.A ≫ S.retraction_.app A.A) ≫
        F.ε.app A.A := by simp only [Category.assoc]
    _ = A.a ≫ F.ε.app A.A := by
      exact congrArg (fun f ↦ A.a ≫ f ≫ F.ε.app A.A)
        (S.comul_retraction A.A) |>.trans (by simp)
    _ = 𝟙 A.A := A.counit

/-- Given `S : F.Coseparable`, every Eilenberg--Moore coalgebra is a retract of the
cofree coalgebra on its underlying carrier. -/
noncomputable def coalgebraCoactionSplitMono (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    SplitMono (F.adj.unit.app A) where
  retraction := S.coalgebraRetraction A
  id := by
    apply Comonad.Coalgebra.Hom.ext
    simpa only [Comonad.Coalgebra.comp_f, Comonad.Coalgebra.id_f, Comonad.adj_unit,
      Functor.id_obj] using S.coaction_coalgebraRetraction A

/-- For a fixed `S : F.Coseparable`, the coalgebra-linear retractions are natural in
Eilenberg--Moore coalgebra morphisms. -/
theorem coalgebraRetraction_naturality (S : F.Coseparable)
    {A B : Comonad.Coalgebra F} (f : A ⟶ B) :
    F.cofree.map f.f ≫ S.coalgebraRetraction B =
      S.coalgebraRetraction A ≫ f := by
  apply Comonad.Coalgebra.Hom.ext
  change F.map f.f ≫
      (F.map B.a ≫ S.retraction_.app B.A ≫ F.ε.app B.A) =
    (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) ≫ f.f
  have hcoaction : F.map A.a ≫ F.map (F.map f.f) =
      F.map f.f ≫ F.map B.a := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map f.h
  have hretraction : F.map (F.map f.f) ≫ S.retraction_.app B.A =
      S.retraction_.app A.A ≫ F.map f.f := by
    simpa only [Functor.comp_map] using S.retraction_.naturality f.f
  have hcounit : F.map f.f ≫ F.ε.app B.A = F.ε.app A.A ≫ f.f := by
    simpa only [Functor.id_map] using F.ε.naturality f.f
  calc
    F.map f.f ≫ (F.map B.a ≫ S.retraction_.app B.A ≫ F.ε.app B.A) =
        (F.map f.f ≫ F.map B.a) ≫
          S.retraction_.app B.A ≫ F.ε.app B.A := by
            simp only [Category.assoc]
    _ = (F.map A.a ≫ F.map (F.map f.f)) ≫
        S.retraction_.app B.A ≫ F.ε.app B.A := by
      exact congrArg
        (fun q ↦ q ≫ S.retraction_.app B.A ≫ F.ε.app B.A)
        hcoaction.symm
    _ = F.map A.a ≫
        (F.map (F.map f.f) ≫ S.retraction_.app B.A) ≫
          F.ε.app B.A := by simp only [Category.assoc]
    _ = F.map A.a ≫
        (S.retraction_.app A.A ≫ F.map f.f) ≫ F.ε.app B.A := by
      exact congrArg (fun q ↦ F.map A.a ≫ q ≫ F.ε.app B.A) hretraction
    _ = F.map A.a ≫ S.retraction_.app A.A ≫
        (F.map f.f ≫ F.ε.app B.A) := by simp only [Category.assoc]
    _ = F.map A.a ≫ S.retraction_.app A.A ≫
        (F.ε.app A.A ≫ f.f) := by
      exact congrArg
        (fun q ↦ F.map A.a ≫ S.retraction_.app A.A ≫ q) hcounit
    _ = (F.map A.a ≫ S.retraction_.app A.A ≫ F.ε.app A.A) ≫ f.f := by
      simp only [Category.assoc]

/-- Given `S : F.Coseparable`, its retractions from cofree coalgebras assemble to a
natural transformation. -/
noncomputable def coalgebraRetractionNatTrans (S : F.Coseparable) :
    F.forget ⋙ F.cofree ⟶
      𝟭 (Comonad.Coalgebra F) where
  app := S.coalgebraRetraction
  naturality := fun _ _ f ↦ S.coalgebraRetraction_naturality f

/-- Given `S : F.Coseparable`, every Eilenberg--Moore coalgebra is naturally a retract
of the cofree coalgebra on its carrier. -/
@[reassoc]
theorem coalgebraCoactionNatTrans_retraction (S : F.Coseparable) :
    F.adj.unit ≫ S.coalgebraRetractionNatTrans =
      𝟙 (𝟭 (Comonad.Coalgebra F)) := by
  ext A
  simpa only [NatTrans.comp_app, NatTrans.id_app, coalgebraRetractionNatTrans,
    Comonad.Coalgebra.comp_f, Comonad.Coalgebra.id_f, Comonad.adj_unit, Functor.id_obj] using
    S.coaction_coalgebraRetraction A

/-- Given `S : F.Coseparable`, the coalgebra coaction, namely the Eilenberg--Moore
adjunction unit, is split monic as a natural transformation. -/
noncomputable def coalgebraCoactionNatSplitMono (S : F.Coseparable) :
    SplitMono (F.adj.unit) where
  retraction := S.coalgebraRetractionNatTrans
  id := S.coalgebraCoactionNatTrans_retraction

/-- For `S : F.Coseparable`, the canonical idempotent on the cofree coalgebra whose
splitting object is `A`. -/
noncomputable def coalgebraProjector (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    F.cofree.obj A.A ⟶ F.cofree.obj A.A :=
  S.coalgebraRetraction A ≫ F.adj.unit.app A

@[simp]
theorem coalgebraProjector_f (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    (S.coalgebraProjector A).f =
      (S.coalgebraRetraction A).f ≫ A.a := by
  simp only [coalgebraProjector, Comonad.Coalgebra.comp_f, Comonad.adj_unit]

/-- For `S : F.Coseparable`, the cofree-coalgebra projector defined by its splitting is
idempotent. -/
theorem coalgebraProjector_idempotent (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    S.coalgebraProjector A ≫ S.coalgebraProjector A = S.coalgebraProjector A := by
  apply Comonad.Coalgebra.Hom.ext
  simp only [Comonad.Coalgebra.comp_f, coalgebraProjector_f]
  rw [Category.assoc]
  slice_lhs 2 3 => exact S.coaction_coalgebraRetraction A
  simp only [Category.id_comp]

/-- For a fixed `S : F.Coseparable`, the cofree-coalgebra projectors assemble naturally
over the co-Eilenberg--Moore category. -/
noncomputable def coalgebraProjectorNatTrans (S : F.Coseparable) :
    F.forget ⋙ F.cofree ⟶
      F.forget ⋙ F.cofree :=
  S.coalgebraRetractionNatTrans ≫ F.adj.unit

@[simp]
theorem coalgebraProjectorNatTrans_app (S : F.Coseparable)
    (A : Comonad.Coalgebra F) :
    S.coalgebraProjectorNatTrans.app A = S.coalgebraProjector A := rfl

/-- For `S : F.Coseparable`, the resulting natural cofree-coalgebra projector is
idempotent. -/
theorem coalgebraProjectorNatTrans_idempotent (S : F.Coseparable) :
    S.coalgebraProjectorNatTrans ≫ S.coalgebraProjectorNatTrans =
      S.coalgebraProjectorNatTrans := by
  ext A
  exact congrArg (fun f ↦ f.f) (S.coalgebraProjector_idempotent A)

end Comonad.Coseparable

end CategoryTheory
