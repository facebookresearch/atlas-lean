/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import MathlibExt.AlgebraicTopology.SimplicialObject.AugmentedWhiskering
import MathlibExt.AlgebraicTopology.SimplicialObject.HomOfComponents

/-!
# Transport of augmented comonad bar resolutions

An invertible intertwiner respecting counit and comultiplication compares the original
resolutions in all degrees. The point comparison is the identity. The bar convention
is that of Weibel, *An Introduction to Homological Algebra*, §8.6.4.
-/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Comonad

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (G : Comonad C) (H : Comonad D) (F : C ⥤ D)
  (α : G.toFunctor ⋙ F ≅ F ⋙ H.toFunctor)

local notation "P[" n "]" => comonadPow G n
local notation "Q[" n "]" => comonadPow H n
local notation "Δ[" n "]" => op (SimplexCategory.mk n)

private def powerIso (n : ℕ) (X : C) : F.obj (P[n].obj X) ≅ Q[n].obj (F.obj X) :=
  match n with
  | 0 => Iso.refl _
  | n + 1 => powerIso n (G.obj X) ≪≫ Q[n].mapIso (α.app X)

private lemma power_succ (n : ℕ) (X : C) :
    (powerIso G H F α (n + 1) X).hom =
      (powerIso G H F α n (G.obj X)).hom ≫ Q[n].map (α.hom.app X) := rfl

private lemma power_naturality (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    F.map (P[n].map f) ≫ (powerIso G H F α n Y).hom =
      (powerIso G H F α n X).hom ≫ Q[n].map (F.map f) := by
  induction n generalizing X Y with
  | zero => simp [powerIso]
  | succ n ih =>
    rw [power_succ, power_succ, ← Category.assoc]
    change (F.map (P[n].map (G.map f)) ≫ (powerIso G H F α n (G.obj Y)).hom) ≫
        Q[n].map (α.hom.app Y) =
      ((powerIso G H F α n (G.obj X)).hom ≫ Q[n].map (α.hom.app X)) ≫
        Q[n].map (H.map (F.map f))
    rw [ih (G.map f), Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun a ↦ (powerIso G H F α n (G.obj X)).hom ≫ Q[n].map a)
      (α.hom.naturality f)

variable (counit : ∀ X, α.hom.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X))
  (comult : ∀ X, F.map (G.δ.app X) ≫ α.hom.app (G.obj X) ≫ H.map (α.hom.app X) =
    α.hom.app X ≫ H.δ.app (F.obj X))

include counit in
private lemma power_epsilon (n : ℕ) (i : Fin (n + 1)) (X : C) :
    F.map (epsilonAtPos G n i X) ≫ (powerIso G H F α n X).hom =
      (powerIso G H F α (n + 1) X).hom ≫ epsilonAtPos H n i (F.obj X) := by
  induction n generalizing X with
  | zero =>
    change F.map (G.ε.app X) ≫ 𝟙 _ = (𝟙 _ ≫ α.hom.app X) ≫ H.ε.app (F.obj X)
    simpa only [Category.comp_id, Category.id_comp] using (counit X).symm
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change F.map (P[n + 1].map (G.ε.app X)) ≫ (powerIso G H F α (n + 1) X).hom =
        (powerIso G H F α (n + 2) X).hom ≫ Q[n + 1].map (H.ε.app (F.obj X))
      refine (power_naturality G H F α (n + 1) (X := G.obj X) (Y := X)
        (G.ε.app X)).trans ?_
      rw [power_succ G H F α (n + 1) X, Category.assoc, ← Functor.map_comp]
      exact congrArg (fun a ↦ (powerIso G H F α (n + 1) (G.obj X)).hom ≫ Q[n + 1].map a)
        (counit X).symm
    | succ j =>
      change F.map (epsilonAtPos G n j (G.obj X)) ≫ (powerIso G H F α (n + 1) X).hom =
        (powerIso G H F α (n + 2) X).hom ≫ epsilonAtPos H n j (H.obj (F.obj X))
      rw [power_succ G H F α n, power_succ G H F α (n + 1), ← Category.assoc, ih,
        Category.assoc, Category.assoc]
      exact congrArg (fun a ↦ (powerIso G H F α (n + 1) (G.obj X)).hom ≫ a)
        (epsilonAtPos_naturality H n j (α.hom.app X)).symm

include comult in
private lemma power_delta (n : ℕ) (i : Fin n) (X : C) :
    F.map (deltaAtPos G n i X) ≫ (powerIso G H F α (n + 1) X).hom =
      (powerIso G H F α n X).hom ≫ deltaAtPos H n i (F.obj X) := by
  induction n generalizing X with
  | zero => exact isEmptyElim i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change F.map (P[n].map (G.δ.app X)) ≫ (powerIso G H F α (n + 2) X).hom =
        (powerIso G H F α (n + 1) X).hom ≫ Q[n].map (H.δ.app (F.obj X))
      rw [power_succ G H F α (n + 1), power_succ G H F α n (G.obj X),
        power_succ G H F α n X]
      change F.map (P[n].map (G.δ.app X)) ≫
          ((powerIso G H F α n (G.obj (G.obj X))).hom ≫ Q[n].map (α.hom.app (G.obj X))) ≫
            Q[n].map (H.map (α.hom.app X)) =
        ((powerIso G H F α n (G.obj X)).hom ≫ Q[n].map (α.hom.app X)) ≫
          Q[n].map (H.δ.app (F.obj X))
      simp only [Category.assoc]
      let d : G.obj X ⟶ G.obj (G.obj X) := G.δ.app X
      rw [← Category.assoc (F.map (P[n].map (G.δ.app X))), ← show d = G.δ.app X from rfl,
        power_naturality G H F α n d]
      simp only [Category.assoc, ← Functor.map_comp]
      exact congrArg (fun a ↦ (powerIso G H F α n (G.obj X)).hom ≫ Q[n].map a) (comult X)
    | succ j =>
      change F.map (deltaAtPos G n j (G.obj X)) ≫ (powerIso G H F α (n + 2) X).hom =
        (powerIso G H F α (n + 1) X).hom ≫ deltaAtPos H n j (H.obj (F.obj X))
      rw [power_succ G H F α (n + 1) X, power_succ G H F α n X, ← Category.assoc, ih,
        Category.assoc, Category.assoc]
      exact congrArg (fun a ↦ (powerIso G H F α n (G.obj X)).hom ≫ a)
        (deltaAtPos_naturality H n j (α.hom.app X)).symm

local notation "W" => SimplicialObject.Augmented.whiskeringObj C D F

private def levelIso (X : C) (n : ℕ) :
    ((W).obj (resolutionAugmented G X)).left.obj Δ[n] ≅
      (resolutionAugmented H (F.obj X)).left.obj Δ[n] :=
  powerIso G H F α (n + 1) X

include counit comult in
private def barMap (X : C) :
    ((W).obj (resolutionAugmented G X)).left ⟶ (resolutionAugmented H (F.obj X)).left :=
  SimplicialObject.homOfComponents (fun n ↦ (levelIso G H F α X n).hom)
    (fun {n} i ↦ by
      change (levelIso G H F α X (n + 1)).hom ≫
          (resolutionBar H (F.obj X)).map (SimplexCategory.δ i).op =
        F.map ((resolutionBar G X).map (SimplexCategory.δ i).op) ≫
          (levelIso G H F α X n).hom
      rw [resolutionBar_map_δ_op, resolutionBar_map_δ_op]
      exact (power_epsilon G H F α counit (n + 1) i.rev X).symm)
    (fun {n} i ↦ by
      change (levelIso G H F α X n).hom ≫
          (resolutionBar H (F.obj X)).map (SimplexCategory.σ i).op =
        F.map ((resolutionBar G X).map (SimplexCategory.σ i).op) ≫
          (levelIso G H F α X (n + 1)).hom
      rw [resolutionBar_map_σ_op, resolutionBar_map_σ_op]
      exact (power_delta G H F α comult (n + 1) i.rev X).symm)

include α counit comult in
private def atObj (X : C) :
    (W).obj (resolutionAugmented G X) ≅ resolutionAugmented H (F.obj X) := by
  let f := barMap G H F α counit comult X
  let e := NatIso.ofComponents (fun d ↦ levelIso G H F α X d.unop.len)
    (fun {a b} g ↦ f.naturality g)
  refine Comma.isoMk e (Iso.refl (F.obj X)) ?_
  change f ≫ (resolutionAugmented H (F.obj X)).hom =
    ((W).obj (resolutionAugmented G X)).hom ≫
      (SimplicialObject.const D).map (𝟙 ((W).obj (resolutionAugmented G X)).right)
  rw [Functor.map_id, Category.comp_id]
  have h₀ : (f ≫ (resolutionAugmented H (F.obj X)).hom).app Δ[0] =
      ((W).obj (resolutionAugmented G X)).hom.app Δ[0] := by
    rw [NatTrans.comp_app, SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk,
      resolutionAugmented_hom_zero, resolutionAugmented_hom_zero]
    change (powerIso G H F α 1 X).hom ≫ H.ε.app (F.obj X) = _
    change (𝟙 _ ≫ α.hom.app X) ≫ H.ε.app (F.obj X) = _
    rw [Category.id_comp]
    exact counit X
  apply NatTrans.ext
  funext d
  let v := (SimplexCategory.const (SimplexCategory.mk 0) d.unop 0).op
  have left := (f ≫ (resolutionAugmented H (F.obj X)).hom).naturality v
  have right := (((W).obj (resolutionAugmented G X)).hom).naturality v
  simp only [Functor.const_obj_map] at left right
  exact (left.trans (Category.comp_id _)).symm.trans
    ((congrArg (fun a ↦ ((W).obj (resolutionAugmented G X)).left.map v ≫ a) h₀).trans
      (right.trans (Category.comp_id _)))

include α counit comult in
/-- An invertible comonad intertwiner preserving counit and comultiplication transports the
native augmented resolution naturally in its point. The degree maps iterate the intertwiner;
the augmentation-point component is the identity. -/
def resolutionAugmentedTransportIso :
    resolutionAugmentedFunctor G ⋙ (W) ≅ F ⋙ resolutionAugmentedFunctor H :=
  NatIso.ofComponents (atObj G H F α counit comult) (by
    intro X Y f
    apply SimplicialObject.Augmented.hom_ext
    · apply NatTrans.ext
      funext d
      obtain ⟨⟨n⟩⟩ := d
      change F.map ((resolutionHom G f).left.app Δ[n]) ≫ (powerIso G H F α (n + 1) Y).hom =
        (powerIso G H F α (n + 1) X).hom ≫ (resolutionHom H (F.map f)).left.app Δ[n]
      rw [resolutionHom_left_app, resolutionHom_left_app]
      exact power_naturality G H F α (n + 1) f
    · change F.map (resolutionHom G f).right ≫ 𝟙 _ =
        𝟙 _ ≫ (resolutionHom H (F.map f)).right
      rw [resolutionHom_right, resolutionHom_right]
      exact (Category.comp_id (F.map f)).trans (Category.id_comp (F.map f)).symm)

end CategoryTheory.Comonad
