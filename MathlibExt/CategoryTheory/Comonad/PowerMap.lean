/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.Cobar
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Comonad morphisms on the actual power functors

A native comonad morphism induces a natural transformation on every right-associated
power. The transformations respect identity and composition. Counit and comultiplication
compatibility propagate to every insertion position, retaining the reversed finite indexing
used by the canonical bar. No bar comparison equation is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.Comonad

variable {C : Type u} [Category.{v} C] {G H J : Comonad C}

/-- The native comonad morphism acts on each actual right-associated power. -/
def powerMap (φ : G ⟶ H) : (n : ℕ) → comonadPow G n ⟶ comonadPow H n
  | 0 => 𝟙 (𝟭 C)
  | n + 1 => Functor.whiskerRight φ.toNatTrans (comonadPow G n) ≫
      Functor.whiskerLeft (H : C ⥤ C) (powerMap φ n)

/-- The zero power map is the identity of the identity functor. -/
@[simp]
theorem powerMap_zero (φ : G ⟶ H) : powerMap φ 0 = 𝟙 (𝟭 C) := rfl

/-- The successor component first applies φ inside the G-power and then changes that power. -/
theorem powerMap_succ_app (φ : G ⟶ H) (n : ℕ) (X : C) :
    (powerMap φ (n + 1)).app X =
      (comonadPow G n).map (φ.app X) ≫ (powerMap φ n).app (H.obj X) := rfl

/-- In degree one the power transformation is the original comonad morphism. -/
@[simp]
theorem powerMap_one_app (φ : G ⟶ H) (X : C) : (powerMap φ 1).app X = φ.app X := by
  change φ.app X ≫ 𝟙 _ = φ.app X
  exact Category.comp_id _

/-- Two successor steps retain the native horizontal composite of φ with itself. -/
theorem powerMap_succ_succ_app (φ : G ⟶ H) (n : ℕ) (X : C) :
    (powerMap φ (n + 2)).app X =
      (comonadPow G n).map (φ.app (G.obj X) ≫ H.map (φ.app X)) ≫
        (powerMap φ n).app (H.obj (H.obj X)) := by
  rw [powerMap_succ_app, powerMap_succ_app]
  change (comonadPow G n).map (G.map (φ.app X)) ≫
      ((comonadPow G n).map (φ.app (H.obj X)) ≫
        (powerMap φ n).app (H.obj (H.obj X))) = _
  rw [← Category.assoc, ← (comonadPow G n).map_comp, φ.naturality (φ.app X)]

/-- Identity comonad maps induce identity transformations in every power. -/
@[simp]
theorem powerMap_id (G : Comonad C) (n : ℕ) : powerMap (𝟙 G) n = 𝟙 (comonadPow G n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply NatTrans.ext
    funext X
    rw [powerMap_succ_app, ih]
    change (comonadPow G n).map (𝟙 (G.obj X)) ≫ 𝟙 _ = 𝟙 _
    rw [(comonadPow G n).map_id, Category.id_comp]

/-- Composition of native comonad maps is retained by every power transformation. -/
@[reassoc]
theorem powerMap_comp (φ : G ⟶ H) (ψ : H ⟶ J) (n : ℕ) :
    powerMap (φ ≫ ψ) n = powerMap φ n ≫ powerMap ψ n := by
  induction n with
  | zero => simp only [powerMap_zero, Category.id_comp]
  | succ n ih =>
    apply NatTrans.ext
    funext X
    rw [NatTrans.comp_app]
    rw [powerMap_succ_app, powerMap_succ_app, powerMap_succ_app, ih]
    change (comonadPow G n).map (φ.app X ≫ ψ.app X) ≫
        ((powerMap φ n).app (J.obj X) ≫ (powerMap ψ n).app (J.obj X)) =
      ((comonadPow G n).map (φ.app X) ≫ (powerMap φ n).app (H.obj X)) ≫
        ((comonadPow H n).map (ψ.app X) ≫ (powerMap ψ n).app (J.obj X))
    rw [(comonadPow G n).map_comp]
    have hn := (powerMap φ n).naturality (ψ.app X)
    calc
      _ = (comonadPow G n).map (φ.app X) ≫
          ((comonadPow G n).map (ψ.app X) ≫ (powerMap φ n).app (J.obj X)) ≫
            (powerMap ψ n).app (J.obj X) := by simp only [Category.assoc]
      _ = (comonadPow G n).map (φ.app X) ≫
          ((powerMap φ n).app (H.obj X) ≫ (comonadPow H n).map (ψ.app X)) ≫
            (powerMap ψ n).app (J.obj X) := by rw [hn]
      _ = _ := by simp only [Category.assoc]

/-- Taking an actual power is functorial in the comonad. -/
def powerFunctor (n : ℕ) : Comonad C ⥤ C ⥤ C where
  obj G := comonadPow G n
  map φ := powerMap φ n
  map_id G := powerMap_id G n
  map_comp φ ψ := powerMap_comp φ ψ n

/-- An actual comonad iso gives an iso of every power functor. -/
def powerIso (e : G ≅ H) (n : ℕ) : comonadPow G n ≅ comonadPow H n :=
  (powerFunctor n).mapIso e

/-- The forward power iso is the power map of the actual forward comonad morphism. -/
@[simp]
theorem powerIso_hom (e : G ≅ H) (n : ℕ) : (powerIso e n).hom = powerMap e.hom n := rfl

/-- The inverse power iso uses the actual inverse comonad morphism. -/
@[simp]
theorem powerIso_inv (e : G ≅ H) (n : ℕ) : (powerIso e n).inv = powerMap e.inv n := rfl

/-- Power maps commute with every actual counit insertion. -/
@[reassoc]
theorem powerMap_epsilonAtPos (φ : G ⟶ H) (n : ℕ) (i : Fin (n + 1)) (X : C) :
    (powerMap φ (n + 1)).app X ≫ epsilonAtPos H n i X =
      epsilonAtPos G n i X ≫ (powerMap φ n).app X := by
  induction n generalizing X with
  | zero =>
    rw [powerMap_one_app]
    change φ.app X ≫ H.ε.app X = G.ε.app X ≫ 𝟙 X
    exact (φ.app_ε X).trans (Category.comp_id _).symm
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (powerMap φ (n + 2)).app X ≫ (comonadPow H (n + 1)).map (H.ε.app X) =
        (comonadPow G (n + 1)).map (G.ε.app X) ≫ (powerMap φ (n + 1)).app X
      rw [powerMap_succ_app, Category.assoc,
        ← (powerMap φ (n + 1)).naturality (H.ε.app X), ← Category.assoc,
        ← (comonadPow G (n + 1)).map_comp, φ.app_ε X]
      rfl
    · change (powerMap φ (n + 2)).app X ≫ epsilonAtPos H n j (H.obj X) =
        epsilonAtPos G n j (G.obj X) ≫ (powerMap φ (n + 1)).app X
      calc
        _ = (comonadPow G (n + 1)).map (φ.app X) ≫
            ((powerMap φ (n + 1)).app (H.obj X) ≫ epsilonAtPos H n j (H.obj X)) := by
          rw [powerMap_succ_app, Category.assoc]
        _ = (comonadPow G (n + 1)).map (φ.app X) ≫
            (epsilonAtPos G n j (H.obj X) ≫ (powerMap φ n).app (H.obj X)) :=
          congrArg (fun f => (comonadPow G (n + 1)).map (φ.app X) ≫ f)
            (ih (X := H.obj X) (i := j))
        _ = ((comonadPow G (n + 1)).map (φ.app X) ≫ epsilonAtPos G n j (H.obj X)) ≫
            (powerMap φ n).app (H.obj X) := (Category.assoc _ _ _).symm
        _ = (epsilonAtPos G n j (G.obj X) ≫ (comonadPow G n).map (φ.app X)) ≫
            (powerMap φ n).app (H.obj X) :=
          congrArg (fun f => f ≫ (powerMap φ n).app (H.obj X))
            (epsilonAtPos_naturality G n j (φ.app X))
        _ = _ := by rw [powerMap_succ_app, Category.assoc]

/-- Power maps commute with every actual comultiplication insertion. -/
@[reassoc]
theorem powerMap_deltaAtPos (φ : G ⟶ H) (n : ℕ) (i : Fin n) (X : C) :
    (powerMap φ n).app X ≫ deltaAtPos H n i X =
      deltaAtPos G n i X ≫ (powerMap φ (n + 1)).app X := by
  induction n generalizing X with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (powerMap φ (n + 1)).app X ≫ (comonadPow H n).map (H.δ.app X) =
        (comonadPow G n).map (G.δ.app X) ≫ (powerMap φ (n + 2)).app X
      rw [powerMap_succ_app, Category.assoc,
        ← (powerMap φ n).naturality (H.δ.app X), ← Category.assoc,
        ← (comonadPow G n).map_comp, φ.app_δ X, powerMap_succ_succ_app]
      rw [(comonadPow G n).map_comp, Category.assoc]
      rfl
    · change (powerMap φ (n + 1)).app X ≫ deltaAtPos H n j (H.obj X) =
        deltaAtPos G n j (G.obj X) ≫ (powerMap φ (n + 2)).app X
      calc
        _ = (comonadPow G n).map (φ.app X) ≫
            ((powerMap φ n).app (H.obj X) ≫ deltaAtPos H n j (H.obj X)) := by
          rw [powerMap_succ_app, Category.assoc]
        _ = (comonadPow G n).map (φ.app X) ≫
            (deltaAtPos G n j (H.obj X) ≫ (powerMap φ (n + 1)).app (H.obj X)) :=
          congrArg (fun f => (comonadPow G n).map (φ.app X) ≫ f)
            (ih (X := H.obj X) (i := j))
        _ = ((comonadPow G n).map (φ.app X) ≫ deltaAtPos G n j (H.obj X)) ≫
            (powerMap φ (n + 1)).app (H.obj X) := (Category.assoc _ _ _).symm
        _ = (deltaAtPos G n j (G.obj X) ≫ (comonadPow G (n + 1)).map (φ.app X)) ≫
            (powerMap φ (n + 1)).app (H.obj X) :=
          congrArg (fun f => f ≫ (powerMap φ (n + 1)).app (H.obj X))
            (deltaAtPos_naturality G n j (φ.app X))
        _ = _ := (Category.assoc _ _ _).trans
          (congrArg (fun f => deltaAtPos G n j (G.obj X) ≫ f)
            (powerMap_succ_app φ (n + 1) X).symm)

/-- The actual reversed counit indexing of the bar is preserved. -/
@[reassoc]
theorem powerMap_cobarEpsilonAtPos (φ : G ⟶ H) (n : ℕ) (i : Fin (n + 1)) (X : C) :
    (powerMap φ (n + 1)).app X ≫ cobarEpsilonAtPos H n i X =
      cobarEpsilonAtPos G n i X ≫ (powerMap φ n).app X :=
  powerMap_epsilonAtPos φ n i.rev X

/-- The actual reversed comultiplication indexing of the bar is preserved. -/
@[reassoc]
theorem powerMap_cobarDeltaAtPos (φ : G ⟶ H) (n : ℕ) (i : Fin n) (X : C) :
    (powerMap φ n).app X ≫ cobarDeltaAtPos H n i X =
      cobarDeltaAtPos G n i X ≫ (powerMap φ (n + 1)).app X :=
  powerMap_deltaAtPos φ n i.rev X

end CategoryTheory.Comonad

end
