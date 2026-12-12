/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.CategoryTheory.Comonad.CobarCosimplicial

/-!
# Functoriality of the two-sided comonadic cobar construction

For a fixed comonad, compatible morphisms of the right and left comodule
functors act on every degree of the two-sided cobar. Their coaction laws
make these maps commute with all cofaces and codegeneracies. The resulting
cosimplicial maps preserve identity and composition and are natural in
both comodule inputs.
-/

@[expose] public section

namespace CategoryTheory
namespace Comonad

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]
variable {G : Comonad C}

section CobarMap

variable {R R' R'' : RightComodule G D} {L L' L'' : LeftComodule A G}

/-- A right comodule morphism commutes with the iterated right coaction.

Dual of `Monad.rightModuleHom_rightActionPow`: the successor case is
definitional, and the base case is the comodule compatibility law. -/
theorem rightComoduleHom_rightCoactionPow (fR : R ⟶ R') (n : ℕ) (X : C) :
    fR.f.app ((comonadPow G n).obj X) ≫ rightCoactionPow G R' n X =
      rightCoactionPow G R n X ≫
        fR.f.app ((comonadPow G (n + 1)).obj X) := by
  induction n generalizing X with
  | zero =>
    simp only [rightCoactionPow]
    exact (RightComodule.hom_condition_app fR X).symm
  | succ n ih =>
    calc
      fR.f.app ((comonadPow G (n + 1)).obj X) ≫
            rightCoactionPow G R' (n + 1) X
          = fR.f.app ((comonadPow G n).obj (G.toFunctor.obj X)) ≫
            rightCoactionPow G R' n (G.toFunctor.obj X) := rfl
      _ = rightCoactionPow G R n (G.toFunctor.obj X) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (G.toFunctor.obj X)) :=
          ih (G.toFunctor.obj X)
      _ = rightCoactionPow G R (n + 1) X ≫
            fR.f.app ((comonadPow G (n + 1 + 1)).obj X) := rfl

/-- Degreewise cobar map for a pair of comodule morphisms.

Dual of `Monad.barMap`: first map the left-morphism component under `G^n`
and `R`, then apply the right-morphism component. -/
noncomputable def cobarMap (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ) :
    cobarObj G R L n ⟶ cobarObj G R' L' n where
  app a :=
    R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
      fR.f.app ((comonadPow G n).obj (L'.functor.obj a))
  naturality a b g := by
    have hL : L.functor.map g ≫ fL.f.app b = fL.f.app a ≫ L'.functor.map g :=
      fL.f.naturality g
    have h_pow_Lmap_fL :
        (comonadPow G n).map (L.functor.map g) ≫
            (comonadPow G n).map (fL.f.app b) =
          (comonadPow G n).map (L.functor.map g ≫ fL.f.app b) := by
      rw [(comonadPow G n).map_comp]
    have h_pow_fL_Lmap :
        (comonadPow G n).map (fL.f.app a) ≫
            (comonadPow G n).map (L'.functor.map g) =
          (comonadPow G n).map (fL.f.app a ≫ L'.functor.map g) := by
      rw [(comonadPow G n).map_comp]
    have h_fR : R.functor.map ((comonadPow G n).map (L'.functor.map g)) ≫
        fR.f.app ((comonadPow G n).obj (L'.functor.obj b)) =
        fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
          R'.functor.map ((comonadPow G n).map (L'.functor.map g)) :=
      fR.f.naturality ((comonadPow G n).map (L'.functor.map g))
    have hR_comb1 : R.functor.map ((comonadPow G n).map (L.functor.map g)) ≫
        R.functor.map ((comonadPow G n).map (fL.f.app b)) =
        R.functor.map ((comonadPow G n).map (L.functor.map g) ≫
          (comonadPow G n).map (fL.f.app b)) := by
      rw [← R.functor.map_comp]
    have hR_comb2 : R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
        R.functor.map ((comonadPow G n).map (L'.functor.map g)) =
        R.functor.map ((comonadPow G n).map (fL.f.app a) ≫
          (comonadPow G n).map (L'.functor.map g)) := by
      rw [← R.functor.map_comp]
    calc
      R.functor.map ((comonadPow G n).map (L.functor.map g)) ≫
          (R.functor.map ((comonadPow G n).map (fL.f.app b)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj b)))
          = (R.functor.map ((comonadPow G n).map (L.functor.map g)) ≫
              R.functor.map ((comonadPow G n).map (fL.f.app b))) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj b)) := by
        rw [Category.assoc]
      _ = R.functor.map ((comonadPow G n).map (L.functor.map g) ≫
              (comonadPow G n).map (fL.f.app b)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj b)) := by
        rw [hR_comb1]
      _ = R.functor.map ((comonadPow G n).map (L.functor.map g ≫ fL.f.app b)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj b)) := by
        rw [← h_pow_Lmap_fL]
      _ = R.functor.map ((comonadPow G n).map (fL.f.app a ≫ L'.functor.map g)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj b)) := by
        rw [hL]
      _ = R.functor.map ((comonadPow G n).map (fL.f.app a) ≫
              (comonadPow G n).map (L'.functor.map g)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj b)) := by
        rw [h_pow_fL_Lmap]
      _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
              R.functor.map ((comonadPow G n).map (L'.functor.map g))) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj b)) := by
        rw [hR_comb2]
      _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (R.functor.map ((comonadPow G n).map (L'.functor.map g)) ≫
              fR.f.app ((comonadPow G n).obj (L'.functor.obj b))) := by
        rw [Category.assoc]
      _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
              R'.functor.map ((comonadPow G n).map (L'.functor.map g))) := by
        rw [h_fR]
      _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
              fR.f.app ((comonadPow G n).obj (L'.functor.obj a))) ≫
            R'.functor.map ((comonadPow G n).map (L'.functor.map g)) := by
        rw [Category.assoc]

/-- Components of the degreewise cobar map. -/
@[simp] lemma cobarMap_app (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ) (a : A) :
    (cobarMap fR fL n).app a =
      R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
        fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) := rfl

/-- The right-morphism component can be moved past the mapped left component.

Reused in the composition law. -/
lemma cobarMap_app_alt (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ) (a : A) :
    (cobarMap fR fL n).app a =
      fR.f.app ((comonadPow G n).obj (L.functor.obj a)) ≫
        R'.functor.map ((comonadPow G n).map (fL.f.app a)) :=
  fR.f.naturality ((comonadPow G n).map (fL.f.app a))

/-- Identity comodule morphisms induce the identity cobar map. -/
@[simp] lemma cobarMap_id (R : RightComodule G D) (L : LeftComodule A G)
    (n : ℕ) :
    cobarMap (𝟙 R) (𝟙 L) n = 𝟙 (cobarObj G R L n) := by
  ext a
  simp

/-- Cobar maps compose componentwise. -/
@[simp] lemma cobarMap_comp (fR : R ⟶ R') (gR : R' ⟶ R'')
    (fL : L ⟶ L') (gL : L' ⟶ L'') (n : ℕ) :
    cobarMap fR fL n ≫ cobarMap gR gL n =
      cobarMap (fR ≫ gR) (fL ≫ gL) n := by
  ext a
  simp only [cobarMap_app, NatTrans.comp_app, RightComodule.comp_f,
    LeftComodule.comp_f, Category.assoc]
  have h_swap : fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
      R'.functor.map ((comonadPow G n).map (gL.f.app a)) =
      R.functor.map ((comonadPow G n).map (gL.f.app a)) ≫
        fR.f.app ((comonadPow G n).obj (L''.functor.obj a)) := by
    rw [← fR.f.naturality ((comonadPow G n).map (gL.f.app a))]
  calc
    R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
        fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
          R'.functor.map ((comonadPow G n).map (gL.f.app a)) ≫
            gR.f.app ((comonadPow G n).obj (L''.functor.obj a))
        = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
              R'.functor.map ((comonadPow G n).map (gL.f.app a))) ≫
            gR.f.app ((comonadPow G n).obj (L''.functor.obj a)) := by
      simp only [Category.assoc]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (R.functor.map ((comonadPow G n).map (gL.f.app a)) ≫
              fR.f.app ((comonadPow G n).obj (L''.functor.obj a))) ≫
            gR.f.app ((comonadPow G n).obj (L''.functor.obj a)) := by
      rw [h_swap]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            R.functor.map ((comonadPow G n).map (gL.f.app a)) ≫
            fR.f.app ((comonadPow G n).obj (L''.functor.obj a)) ≫
              gR.f.app ((comonadPow G n).obj (L''.functor.obj a)) := by
      simp only [Category.assoc]
    _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            R.functor.map ((comonadPow G n).map (gL.f.app a))) ≫
            fR.f.app ((comonadPow G n).obj (L''.functor.obj a)) ≫
              gR.f.app ((comonadPow G n).obj (L''.functor.obj a)) := by
      simp only [Category.assoc]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a) ≫
              (comonadPow G n).map (gL.f.app a)) ≫
            fR.f.app ((comonadPow G n).obj (L''.functor.obj a)) ≫
              gR.f.app ((comonadPow G n).obj (L''.functor.obj a)) := by
      rw [← R.functor.map_comp]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a ≫ gL.f.app a)) ≫
            fR.f.app ((comonadPow G n).obj (L''.functor.obj a)) ≫
              gR.f.app ((comonadPow G n).obj (L''.functor.obj a)) := by
      rw [← (comonadPow G n).map_comp]

section CofaceComp

/-- The zeroth coface commutes with cobar maps in dual order.

Dual of `Monad.barMap_barFace_zero`: the iterated right coaction meets the
cobar map, and the two meeting lemmas enter with opposite orientation. -/
theorem cobarCoface_cobarMap_zero (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ) :
    cobarCoface (G := G) (R := R) (L := L) n ⟨0, by omega⟩ ≫
        cobarMap fR fL (n + 1) =
      cobarMap fR fL n ≫
        cobarCoface (G := G) (R := R') (L := L') n ⟨0, by omega⟩ := by
  ext a
  simp only [cobarMap_app, NatTrans.comp_app, cobarCoface_right]
  have h_fR_coact := rightComoduleHom_rightCoactionPow fR n (L'.functor.obj a)
  have h_nat : R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
      rightCoactionPow G R n (L'.functor.obj a) =
      rightCoactionPow G R n (L.functor.obj a) ≫
        R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) :=
    rightCoactionPow_naturality G R n (fL.f.app a)
  calc
    rightCoactionPow G R n (L.functor.obj a) ≫
        (R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) ≫
          fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)))
        = (rightCoactionPow G R n (L.functor.obj a) ≫
            R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a))) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [← Category.assoc]
    _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            rightCoactionPow G R n (L'.functor.obj a)) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [h_nat.symm]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (rightCoactionPow G R n (L'.functor.obj a) ≫
              fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a))) := by
      rw [Category.assoc]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
              rightCoactionPow G R' n (L'.functor.obj a)) := by
      rw [h_fR_coact.symm]
    _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj a))) ≫
            rightCoactionPow G R' n (L'.functor.obj a) := by
      rw [Category.assoc]

/-- The last coface commutes with cobar maps in dual order.

Dual of `Monad.barMap_barFace_last`: the left coaction meets the cobar map
through the left-comodule compatibility law. -/
theorem cobarCoface_cobarMap_last (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ) :
    cobarCoface (G := G) (R := R) (L := L) n ⟨n + 1, by omega⟩ ≫
        cobarMap fR fL (n + 1) =
      cobarMap fR fL n ≫
        cobarCoface (G := G) (R := R') (L := L') n ⟨n + 1, by omega⟩ := by
  ext a
  simp only [cobarMap_app, NatTrans.comp_app, cobarCoface_left]
  have h_swap : R.functor.map ((comonadPow G n).map (L'.coaction.app a)) ≫
      fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) =
      fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
        R'.functor.map ((comonadPow G n).map (L'.coaction.app a)) :=
    fR.f.naturality ((comonadPow G n).map (L'.coaction.app a))
  have hL : L.coaction.app a ≫ G.map (fL.f.app a) =
      fL.f.app a ≫ L'.coaction.app a :=
    LeftComodule.hom_condition_app fL a
  calc
    R.functor.map ((comonadPow G n).map (L.coaction.app a)) ≫
        (R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) ≫
          fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)))
        = (R.functor.map ((comonadPow G n).map (L.coaction.app a)) ≫
            R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a))) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [← Category.assoc]
    _ = R.functor.map ((comonadPow G n).map (L.coaction.app a) ≫
            (comonadPow G (n + 1)).map (fL.f.app a)) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [← R.functor.map_comp]
    _ = R.functor.map ((comonadPow G n).map (L.coaction.app a) ≫
            (comonadPow G n).map (G.map (fL.f.app a))) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := rfl
    _ = R.functor.map ((comonadPow G n).map
            (L.coaction.app a ≫ G.map (fL.f.app a))) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [← (comonadPow G n).map_comp]
    _ = R.functor.map ((comonadPow G n).map
            (fL.f.app a ≫ L'.coaction.app a)) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [hL]
    _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            R.functor.map ((comonadPow G n).map (L'.coaction.app a))) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [(comonadPow G n).map_comp, R.functor.map_comp]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (R.functor.map ((comonadPow G n).map (L'.coaction.app a)) ≫
              fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a))) := by
      rw [Category.assoc]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
              R'.functor.map ((comonadPow G n).map (L'.coaction.app a))) := by
      rw [h_swap]
    _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj a))) ≫
            R'.functor.map ((comonadPow G n).map (L'.coaction.app a)) := by
      rw [← Category.assoc]

/-- An interior coface commutes with cobar maps in dual order.

Dual of `Monad.barMap_barFace_middle`: both cofaces reduce to `R`-mapped
`cobarDeltaAtPos`, and the meeting lemmas are its naturality and the
naturality of `fR`. -/
theorem cobarCoface_cobarMap_middle (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ)
    (k : Fin n) :
    let i : Fin (n + 2) := ⟨k.val + 1, by omega⟩
    cobarCoface (G := G) (R := R) (L := L) n i ≫ cobarMap fR fL (n + 1) =
      cobarMap fR fL n ≫
        cobarCoface (G := G) (R := R') (L := L') n i := by
  intro i
  ext a
  have hi_eq : i = ⟨k.val + 1, by omega⟩ := rfl
  have h0 : ¬ (i.val = 0) := by simp [hi_eq]
  have hlast : ¬ (i.val = n + 1) := by simp [hi_eq]; omega
  have h_mid : ∀ {S : RightComodule G D} {M : LeftComodule A G},
      (cobarCoface (G := G) (R := S) (L := M) n i).app a =
        S.functor.map (cobarDeltaAtPos G n k (M.functor.obj a)) := by
    intro S M
    have hk : i.val - 1 < n := by
      have : i.val - 1 = k.val := by simp [hi_eq]
      rw [this]
      exact k.isLt
    have hk_eq : (⟨i.val - 1, hk⟩ : Fin n) = k := by apply Fin.ext; simp [hi_eq]
    have h_app : cobarCofaceApp (G := G) (R := S) (L := M) n i a =
        S.functor.map (cobarDeltaAtPos G n ⟨i.val - 1, hk⟩ (M.functor.obj a)) := by
      unfold cobarCofaceApp; rw [dite_eq_right h0, dite_eq_right hlast]
    calc
      (cobarCoface (G := G) (R := S) (L := M) n i).app a = cobarCofaceApp n i a :=
        rfl
      _ = S.functor.map (cobarDeltaAtPos G n ⟨i.val - 1, hk⟩ (M.functor.obj a)) :=
        h_app
      _ = S.functor.map (cobarDeltaAtPos G n k (M.functor.obj a)) := by rw [hk_eq]
  simp only [cobarMap_app, NatTrans.comp_app, h_mid]
  have h_fR_swap : R.functor.map (cobarDeltaAtPos G n k (L'.functor.obj a)) ≫
      fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) =
      fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
        R'.functor.map (cobarDeltaAtPos G n k (L'.functor.obj a)) := by
    exact fR.f.naturality (cobarDeltaAtPos G n k (L'.functor.obj a))
  have h_delta_nat :
      cobarDeltaAtPos G n k (L.functor.obj a) ≫
          (comonadPow G (n + 1)).map (fL.f.app a) =
        (comonadPow G n).map (fL.f.app a) ≫
          cobarDeltaAtPos G n k (L'.functor.obj a) :=
    (cobarDeltaAtPos_naturality G n k (fL.f.app a)).symm
  calc
    R.functor.map (cobarDeltaAtPos G n k (L.functor.obj a)) ≫
        (R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) ≫
          fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)))
        = (R.functor.map (cobarDeltaAtPos G n k (L.functor.obj a)) ≫
            R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a))) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [← Category.assoc]
    _ = R.functor.map (cobarDeltaAtPos G n k (L.functor.obj a) ≫
            (comonadPow G (n + 1)).map (fL.f.app a)) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [← R.functor.map_comp]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a) ≫
            cobarDeltaAtPos G n k (L'.functor.obj a)) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [h_delta_nat]
    _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            R.functor.map (cobarDeltaAtPos G n k (L'.functor.obj a))) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) := by
      rw [R.functor.map_comp]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (R.functor.map (cobarDeltaAtPos G n k (L'.functor.obj a)) ≫
              fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a))) := by
      rw [Category.assoc]
    _ = R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            (fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) ≫
              R'.functor.map (cobarDeltaAtPos G n k (L'.functor.obj a))) := by
      rw [h_fR_swap]
    _ = (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj a))) ≫
            R'.functor.map (cobarDeltaAtPos G n k (L'.functor.obj a)) := by
      rw [← Category.assoc]

/-- Every coface commutes with cobar maps in dual order.

Dual of `Monad.barMap_barFace`: index trichotomy dispatches to the zeroth,
last, and interior cases. -/
theorem cobarCoface_cobarMap (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ)
    (j : Fin (n + 2)) :
    cobarCoface (G := G) (R := R) (L := L) n j ≫ cobarMap fR fL (n + 1) =
      cobarMap fR fL n ≫
        cobarCoface (G := G) (R := R') (L := L') n j := by
  by_cases h0 : j.val = 0
  · have hj : j = ⟨0, by omega⟩ := by ext; omega
    rw [hj]
    exact cobarCoface_cobarMap_zero fR fL n
  · by_cases hlast : j.val = n + 1
    · have hj : j = ⟨n + 1, by omega⟩ := by ext; omega
      rw [hj]
      exact cobarCoface_cobarMap_last fR fL n
    · have hk : j.val - 1 < n := by omega
      let k : Fin n := ⟨j.val - 1, hk⟩
      have hj : j = ⟨k.val + 1, by omega⟩ := by
        apply Fin.ext
        simp only [k]
        omega
      rw [hj]
      exact cobarCoface_cobarMap_middle fR fL n k

end CofaceComp

section CodegeneracyComp

/-- Every codegeneracy commutes with cobar maps in dual order.

Dual of `Monad.barMap_barDegeneracy`: the counit insertion meets the cobar
map through its naturality and the naturality of `fR`. -/
theorem cobarCodegeneracy_cobarMap (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ)
    (i : Fin (n + 1)) :
    cobarCodegeneracy (G := G) (R := R) (L := L) n i ≫ cobarMap fR fL n =
      cobarMap fR fL (n + 1) ≫
        cobarCodegeneracy (G := G) (R := R') (L := L') n i := by
  ext a
  simp only [cobarMap_app, NatTrans.comp_app, cobarCodegeneracy_app]
  have h_swap : R.functor.map (cobarEpsilonAtPos G n i (L'.functor.obj a)) ≫
      fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) =
      fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) ≫
        R'.functor.map (cobarEpsilonAtPos G n i (L'.functor.obj a)) :=
    fR.f.naturality (cobarEpsilonAtPos G n i (L'.functor.obj a))
  have h_eps_nat :
      cobarEpsilonAtPos G n i (L.functor.obj a) ≫
          (comonadPow G n).map (fL.f.app a) =
        (comonadPow G (n + 1)).map (fL.f.app a) ≫
          cobarEpsilonAtPos G n i (L'.functor.obj a) :=
    (cobarEpsilonAtPos_naturality G n i (fL.f.app a)).symm
  calc
    R.functor.map (cobarEpsilonAtPos G n i (L.functor.obj a)) ≫
        (R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
          fR.f.app ((comonadPow G n).obj (L'.functor.obj a)))
        = (R.functor.map (cobarEpsilonAtPos G n i (L.functor.obj a)) ≫
            R.functor.map ((comonadPow G n).map (fL.f.app a))) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) := by
      rw [← Category.assoc]
    _ = R.functor.map (cobarEpsilonAtPos G n i (L.functor.obj a) ≫
            (comonadPow G n).map (fL.f.app a)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) := by
      rw [← R.functor.map_comp]
    _ = R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a) ≫
            cobarEpsilonAtPos G n i (L'.functor.obj a)) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) := by
      rw [h_eps_nat]
    _ = (R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) ≫
            R.functor.map (cobarEpsilonAtPos G n i (L'.functor.obj a))) ≫
            fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) := by
      rw [R.functor.map_comp]
    _ = R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) ≫
            (R.functor.map (cobarEpsilonAtPos G n i (L'.functor.obj a)) ≫
              fR.f.app ((comonadPow G n).obj (L'.functor.obj a))) := by
      rw [Category.assoc]
    _ = R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) ≫
            (fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a)) ≫
              R'.functor.map (cobarEpsilonAtPos G n i (L'.functor.obj a))) := by
      rw [h_swap]
    _ = (R.functor.map ((comonadPow G (n + 1)).map (fL.f.app a)) ≫
            fR.f.app ((comonadPow G (n + 1)).obj (L'.functor.obj a))) ≫
            R'.functor.map (cobarEpsilonAtPos G n i (L'.functor.obj a)) := by
      rw [← Category.assoc]

end CodegeneracyComp

end CobarMap

section DataOpHom

variable {R R' R'' : RightComodule G D} {L L' L'' : LeftComodule A G}

/-- Opposite-data morphism induced by comodule morphisms.

The direction is forced by the opposite-data packaging: components are opposites of
`cobarMap`, so a forward pair yields a backward morphism
`cobarDataOp G R' L' ⟶ cobarDataOp G R L`. The contravariant `rightOp`
transport turns it back into the forward cosimplicial morphism. -/
noncomputable def cobarDataOpHom (fR : R ⟶ R') (fL : L ⟶ L') :
    cobarDataOp G R' L' ⟶ cobarDataOp G R L where
  app n := (cobarMap fR fL n).op
  w_δ := fun i => by
    simp only [cobarDataOp_δ]
    exact congrArg Quiver.Hom.op (cobarCoface_cobarMap fR fL _ i)
  w_σ := fun i => by
    simp only [cobarDataOp_σ]
    exact congrArg Quiver.Hom.op (cobarCodegeneracy_cobarMap fR fL _ i)

/-- Components of the opposite-data morphism are opposites of `cobarMap`. -/
@[simp] theorem cobarDataOpHom_app (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ) :
    (cobarDataOpHom fR fL).app n = (cobarMap fR fL n).op :=
  rfl

/-- Pointwise components of the opposite-data morphism. -/
@[simp] theorem cobarDataOpHom_app_app (fR : R ⟶ R') (fL : L ⟶ L') (n : ℕ)
    (a : A) :
    ((cobarDataOpHom fR fL).app n).unop.app a =
      R.functor.map ((comonadPow G n).map (fL.f.app a)) ≫
        fR.f.app ((comonadPow G n).obj (L'.functor.obj a)) := by
  rw [cobarDataOpHom_app]
  rfl

/-- Identity comodule morphisms induce the identity data morphism. -/
@[simp] theorem cobarDataOpHom_id (R : RightComodule G D)
    (L : LeftComodule A G) :
    cobarDataOpHom (𝟙 R) (𝟙 L) = 𝟙 (cobarDataOp G R L) := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  simp only [cobarDataOpHom_app, SimplicialObject.id_app, cobarMap_id, op_id]
  rfl

/-- Opposite-data morphisms compose with reversed outer order.

The reversal is the dual counterpart of `Monad.barDataHom_comp`: composing
backward data morphisms adds the underlying pairs forward. -/
@[simp] theorem cobarDataOpHom_comp (fR : R ⟶ R') (gR : R' ⟶ R'')
    (fL : L ⟶ L') (gL : L' ⟶ L'') :
    cobarDataOpHom gR gL ≫ cobarDataOpHom fR fL =
      cobarDataOpHom (fR ≫ gR) (fL ≫ gL) := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  simp only [cobarDataOpHom_app, SimplicialObject.comp_app]
  change (cobarMap gR gL n).op ≫ (cobarMap fR fL n).op = _
  rw [← op_comp, cobarMap_comp]

end DataOpHom

section GenRelOpHom

variable {R R' R'' : RightComodule G D} {L L' L'' : LeftComodule A G}

/-- Generator/relation morphism induced by comodule morphisms.

Backward like the data morphism, via the generic `toGenRelNatTrans`
transport; no simplex-map recursion is reimplemented. -/
noncomputable def cobarGenRelOpHom (fR : R ⟶ R') (fL : L ⟶ L') :
    cobarGenRelOp G R' L' ⟶ cobarGenRelOp G R L :=
  SimplicialObject.Data.toGenRelNatTrans (cobarDataOpHom fR fL)

/-- Generator objects map to opposites of `cobarMap`. -/
@[simp] theorem cobarGenRelOpHom_app_op_mk (fR : R ⟶ R') (fL : L ⟶ L')
    (n : ℕ) :
    (cobarGenRelOpHom fR fL).app
        (Opposite.op (SimplexCategoryGenRel.mk n)) = (cobarMap fR fL n).op :=
  rfl

/-- Arbitrary generator indices map to opposites of `cobarMap`. -/
theorem cobarGenRelOpHom_app_len (fR : R ⟶ R') (fL : L ⟶ L')
    (q : SimplexCategoryGenRelᵒᵖ) :
    (cobarGenRelOpHom fR fL).app q =
      (cobarMap fR fL (Opposite.unop q).len).op := by
  simp only [cobarGenRelOpHom,
    SimplicialObject.Data.toGenRelNatTrans_app_len, cobarDataOpHom_app]
  rfl

/-- Identity comodule morphisms induce the identity generator morphism. -/
theorem cobarGenRelOpHom_id (R : RightComodule G D) (L : LeftComodule A G) :
    cobarGenRelOpHom (𝟙 R) (𝟙 L) = 𝟙 (cobarGenRelOp G R L) := by
  ext q
  simp only [cobarGenRelOpHom_app_len, cobarMap_id]
  rfl

/-- Generator morphisms compose with reversed outer order. -/
theorem cobarGenRelOpHom_comp (fR : R ⟶ R') (gR : R' ⟶ R'')
    (fL : L ⟶ L') (gL : L' ⟶ L'') :
    cobarGenRelOpHom gR gL ≫ cobarGenRelOpHom fR fL =
      cobarGenRelOpHom (fR ≫ gR) (fL ≫ gL) := by
  apply NatTrans.ext
  funext q
  apply Quiver.Hom.unop_inj
  simp only [NatTrans.comp_app, cobarGenRelOpHom_app_len]
  exact cobarMap_comp fR gR fL gL (Opposite.unop q).len

end GenRelOpHom

section CobarHomTransport

variable {R R' R'' : RightComodule G D} {L L' L'' : LeftComodule A G}

/-- Genuine cosimplicial morphism induced by comodule morphisms.

The backward data morphism is transported through `toSimplicialNatTrans` and
the contravariant `NatTrans.rightOp`, which flips it back to the forward
direction, then whiskered with `unopUnop` exactly as in `twoSidedCobar`. -/
noncomputable def twoSidedCobarHom (fR : R ⟶ R') (fL : L ⟶ L') :
    twoSidedCobar G R L ⟶ twoSidedCobar G R' L' :=
  Functor.whiskerRight
    (NatTrans.rightOp
      (SimplicialObject.Data.toSimplicialNatTrans (cobarDataOpHom fR fL)))
    (unopUnop (A ⥤ D))

/-- Cosimplicial components on simplex objects are `cobarMap`. -/
@[simp] theorem twoSidedCobarHom_app_mk (fR : R ⟶ R') (fL : L ⟶ L')
    (n : ℕ) :
    (twoSidedCobarHom fR fL).app (SimplexCategory.mk n) = cobarMap fR fL n :=
  rfl

/-- Cosimplicial components at an arbitrary simplex are `cobarMap`. -/
theorem twoSidedCobarHom_app (fR : R ⟶ R') (fL : L ⟶ L')
    (Δ : SimplexCategory) :
    (twoSidedCobarHom fR fL).app Δ = cobarMap fR fL Δ.len :=
  rfl

/-- Pointwise cosimplicial components are `cobarMap` components. -/
@[simp] theorem twoSidedCobarHom_app_app (fR : R ⟶ R') (fL : L ⟶ L')
    (Δ : SimplexCategory) (a : A) :
    ((twoSidedCobarHom fR fL).app Δ).app a =
      (R.functor.map ((comonadPow G Δ.len).map (fL.f.app a)) ≫
        fR.f.app ((comonadPow G Δ.len).obj (L'.functor.obj a))) := by
  rw [twoSidedCobarHom_app]
  rfl

/-- Identity comodule morphisms induce the identity cosimplicial morphism. -/
theorem twoSidedCobarHom_id (R : RightComodule G D) (L : LeftComodule A G) :
    twoSidedCobarHom (𝟙 R) (𝟙 L) = 𝟙 (twoSidedCobar G R L) := by
  ext Δ a
  simp only [twoSidedCobarHom_app, cobarMap_id]
  rfl

/-- Cosimplicial morphisms compose componentwise. -/
theorem twoSidedCobarHom_comp (fR : R ⟶ R') (gR : R' ⟶ R'')
    (fL : L ⟶ L') (gL : L' ⟶ L'') :
    twoSidedCobarHom fR fL ≫ twoSidedCobarHom gR gL =
      twoSidedCobarHom (fR ≫ gR) (fL ≫ gL) := by
  ext Δ a
  simp only [twoSidedCobarHom_app]
  calc
    (cobarMap fR fL Δ.len).app a ≫
        (cobarMap gR gL Δ.len).app a
        = (cobarMap fR fL Δ.len ≫
          cobarMap gR gL Δ.len).app a := by
      simp only [NatTrans.comp_app]
    _ = (cobarMap (fR ≫ gR) (fL ≫ gL) Δ.len).app a := by
      rw [cobarMap_comp]

end CobarHomTransport

section CobarIsoTransport

variable {R R' : RightComodule G D} {L L' : LeftComodule A G}

/-- Invariance of the two-sided cobar under comodule isomorphisms.

Dual of `Monad.twoSidedBarIso`. -/
noncomputable def twoSidedCobarIso (eR : R ≅ R') (eL : L ≅ L') :
    twoSidedCobar G R L ≅ twoSidedCobar G R' L' where
  hom := twoSidedCobarHom eR.hom eL.hom
  inv := twoSidedCobarHom eR.inv eL.inv
  hom_inv_id := by
    calc
      twoSidedCobarHom eR.hom eL.hom ≫ twoSidedCobarHom eR.inv eL.inv
          = twoSidedCobarHom (eR.hom ≫ eR.inv) (eL.hom ≫ eL.inv) := by
            rw [← twoSidedCobarHom_comp]
      _ = twoSidedCobarHom (𝟙 R) (𝟙 L) := by
            rw [eR.hom_inv_id, eL.hom_inv_id]
      _ = 𝟙 _ := twoSidedCobarHom_id R L
  inv_hom_id := by
    calc
      twoSidedCobarHom eR.inv eL.inv ≫ twoSidedCobarHom eR.hom eL.hom
          = twoSidedCobarHom (eR.inv ≫ eR.hom) (eL.inv ≫ eL.hom) := by
            rw [← twoSidedCobarHom_comp]
      _ = twoSidedCobarHom (𝟙 R') (𝟙 L') := by
            rw [eR.inv_hom_id, eL.inv_hom_id]
      _ = 𝟙 _ := twoSidedCobarHom_id R' L'

/-- Forward component of the cobar isomorphism. -/
@[simp] theorem twoSidedCobarIso_hom (eR : R ≅ R') (eL : L ≅ L') :
    (twoSidedCobarIso eR eL).hom = twoSidedCobarHom eR.hom eL.hom :=
  rfl

/-- Backward component of the cobar isomorphism. -/
@[simp] theorem twoSidedCobarIso_inv (eR : R ≅ R') (eL : L ≅ L') :
    (twoSidedCobarIso eR eL).inv = twoSidedCobarHom eR.inv eL.inv :=
  rfl

/-- Forward components at an arbitrary simplex are `cobarMap`. -/
theorem twoSidedCobarIso_hom_app (eR : R ≅ R') (eL : L ≅ L')
    (Δ : SimplexCategory) :
    (twoSidedCobarIso eR eL).hom.app Δ =
      cobarMap eR.hom eL.hom Δ.len := by
  rw [twoSidedCobarIso_hom]
  exact twoSidedCobarHom_app _ _ _

/-- Backward components at an arbitrary simplex are `cobarMap`. -/
theorem twoSidedCobarIso_inv_app (eR : R ≅ R') (eL : L ≅ L')
    (Δ : SimplexCategory) :
    (twoSidedCobarIso eR eL).inv.app Δ =
      cobarMap eR.inv eL.inv Δ.len := by
  rw [twoSidedCobarIso_inv]
  exact twoSidedCobarHom_app _ _ _

/-- Pointwise forward components of the cobar isomorphism. -/
@[simp] theorem twoSidedCobarIso_hom_app_app (eR : R ≅ R') (eL : L ≅ L')
    (Δ : SimplexCategory) (a : A) :
    (((twoSidedCobarIso eR eL).hom.app Δ).app a) =
      (R.functor.map ((comonadPow G Δ.len).map (eL.hom.f.app a)) ≫
        eR.hom.f.app ((comonadPow G Δ.len).obj (L'.functor.obj a))) := by
  rw [twoSidedCobarIso_hom, twoSidedCobarHom_app]
  rfl

/-- Pointwise backward components of the cobar isomorphism. -/
@[simp] theorem twoSidedCobarIso_inv_app_app (eR : R ≅ R') (eL : L ≅ L')
    (Δ : SimplexCategory) (a : A) :
    (((twoSidedCobarIso eR eL).inv.app Δ).app a) =
      (R'.functor.map ((comonadPow G Δ.len).map (eL.inv.f.app a)) ≫
        eR.inv.f.app ((comonadPow G Δ.len).obj (L.functor.obj a))) := by
  rw [twoSidedCobarIso_inv, twoSidedCobarHom_app]
  rfl

end CobarIsoTransport

section CobarFunctorTransport

/-- Bifunctorial two-sided cobar for a fixed comonad.

Dual of `Monad.twoSidedBarFunctor`: covariant in both comodule variables,
valued in genuine cosimplicial objects. -/
noncomputable def twoSidedCobarFunctor (G : Comonad C) :
    (RightComodule G D × LeftComodule A G) ⥤ CosimplicialObject (A ⥤ D) where
  obj p := twoSidedCobar G p.1 p.2
  map f := twoSidedCobarHom f.1 f.2
  map_id p := by
    obtain ⟨R, L⟩ := p
    exact twoSidedCobarHom_id R L
  map_comp f g := by
    exact (twoSidedCobarHom_comp f.1 g.1 f.2 g.2).symm

/-- Objects of the bifunctor are the two-sided cobar. -/
@[simp] theorem twoSidedCobarFunctor_obj (G : Comonad C)
    (R : RightComodule G D) (L : LeftComodule A G) :
    (twoSidedCobarFunctor G).obj (R, L) = twoSidedCobar G R L :=
  rfl

/-- Morphisms of the bifunctor are the cosimplicial homs. -/
@[simp] theorem twoSidedCobarFunctor_map (G : Comonad C)
    {p q : (RightComodule G D × LeftComodule A G)} (f : p ⟶ q) :
    (twoSidedCobarFunctor G).map f = twoSidedCobarHom f.1 f.2 :=
  rfl

/-- Bifunctor components on simplex objects are `cobarMap`. -/
@[simp] theorem twoSidedCobarFunctor_map_app_mk (G : Comonad C)
    {p q : (RightComodule G D × LeftComodule A G)} (f : p ⟶ q) (n : ℕ) :
    ((twoSidedCobarFunctor G).map f).app (SimplexCategory.mk n) =
      cobarMap f.1 f.2 n :=
  rfl

/-- Bifunctor components at an arbitrary simplex are `cobarMap`. -/
theorem twoSidedCobarFunctor_map_app_len (G : Comonad C)
    {p q : (RightComodule G D × LeftComodule A G)} (f : p ⟶ q)
    (Δ : SimplexCategory) :
    ((twoSidedCobarFunctor G).map f).app Δ = cobarMap f.1 f.2 Δ.len :=
  twoSidedCobarHom_app _ _ _

/-- Bifunctor components at an arbitrary simplex are `cobarMap`. -/
@[simp] theorem twoSidedCobarFunctor_map_app (G : Comonad C)
    {p q : (RightComodule G D × LeftComodule A G)} (f : p ⟶ q)
    (Δ : SimplexCategory) :
    ((twoSidedCobarFunctor G).map f).app Δ = cobarMap f.1 f.2 Δ.len :=
  twoSidedCobarFunctor_map_app_len G f Δ

end CobarFunctorTransport

end Comonad
end CategoryTheory
