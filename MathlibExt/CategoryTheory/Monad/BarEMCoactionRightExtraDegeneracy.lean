/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # The right extra degeneracy of the bar of a free–forgetful coalgebra -/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private abbrev point : Discrete PUnit.{1} := ⟨PUnit.unit⟩

private theorem evaluated_face (A : T.Algebra) {n : ℕ} (i : Fin (n + 2)) :
    (emEvaluatedAugmented A).left.δ i =
      barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) n i point := by
  change emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ i).op) = _
  rw [emBar_map_δ_op]
  rfl

private theorem evaluated_degeneracy (A : T.Algebra) {n : ℕ} (i : Fin (n + 1)) :
    (emEvaluatedAugmented A).left.σ i = T.free.map (barEtaAtPos T n i A.A) := by
  change emEvalAlgebra.map ((emBar A).map (SimplexCategory.σ i).op) = _
  rw [emBar_map_σ_op]
  rfl

private theorem adj_counit_carrier (A : T.Algebra) : (T.adj.counit.app A).f = A.a := by
  change T.toFunctor.map (𝟙 A.A) ≫ A.a = A.a
  rw [Functor.map_id, Category.id_comp]

private theorem adj_comult_carrier (A : T.Algebra) :
    ((T.adj.toComonad).δ.app A).f = T.map (T.η.app A.A) := by
  change T.map (T.η.app A.A ≫ 𝟙 _) = _
  rw [Category.comp_id]

private abbrev coactCarrier (Q : T.adj.toComonad.Coalgebra) : Q.A.A ⟶ T.obj Q.A.A := Q.a.f

private theorem evaluated_augmentation (A : T.Algebra) :
    (emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0)) = T.adj.counit.app A := by
  apply Algebra.Hom.ext
  exact ((whiskeringObj_obj_hom_app_mk T.forget (emEvaluatedAugmented A) 0).symm.trans
    (emLiteralAugmented_hom_zero A)).trans (adj_counit_carrier A).symm

private abbrev iterateCoaction (Q : T.adj.toComonad.Coalgebra) (n : ℕ) :
    (emEvaluatedAugmented Q.A).left.obj (op (SimplexCategory.mk n)) ⟶
      (emEvaluatedAugmented Q.A).left.obj (op (SimplexCategory.mk (n + 1))) :=
  T.free.map ((monadPow T n).map Q.a.f)

private theorem iterateCoaction_face (Q : T.adj.toComonad.Coalgebra) (n : ℕ)
    (i : Fin (n + 2)) :
    iterateCoaction Q (n + 1) ≫ (emEvaluatedAugmented Q.A).left.δ i.castSucc =
      (emEvaluatedAugmented Q.A).left.δ i ≫ iterateCoaction Q n := by
  rw [evaluated_face, evaluated_face]
  cases i using Fin.cases with
  | zero =>
    rw [barFaceApp_of_val_zero rfl, barFaceApp_of_val_zero rfl, rightActionPow_succ]
    exact rightActionPow_naturality T emRightModule n Q.a.f
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      rw [barFaceApp_of_middle (k := Fin.last n) rfl, barFaceApp_of_val_last rfl,
        algebraLeftModule_action_app]
      have hrev : (Fin.last n).rev = 0 := Fin.ext (by simp)
      rw [barMuAtPos_rev, hrev]
      let F := monadPow T n ⋙ T.free
      let t : Q.A.A ⟶ T.obj Q.A.A := coactCarrier Q
      change F.map (T.map t) ≫ F.map (T.μ.app Q.A.A) = F.map Q.A.a ≫ F.map t
      rw [← F.map_comp, ← F.map_comp]
      exact F.congr_map Q.a.h
    | cast j =>
      rw [barFaceApp_of_middle (k := j.castSucc) rfl, barFaceApp_of_middle (k := j) rfl,
        barMuAtPos_rev, barMuAtPos_rev, fin_rev_castSucc]
      let t : Q.A.A ⟶ T.obj Q.A.A := coactCarrier Q
      change T.free.map ((monadPow T (n + 1)).map t) ≫
          T.free.map (muAtPos T (n + 1) j.rev.succ Q.A.A) =
        T.free.map (muAtPos T n j.rev Q.A.A) ≫ T.free.map ((monadPow T n).map t)
      rw [show muAtPos T (n + 1) j.rev.succ Q.A.A =
        muAtPos T n j.rev (T.obj Q.A.A) from muAtPos_succ_eq n j.rev Q.A.A]
      rw [← T.free.map_comp, ← T.free.map_comp]
      exact T.free.congr_map (muAtPos_naturality T n j.rev t)

/-- A coalgebra for the free–forgetful comonad gives an algebra-valued right extra
 degeneracy on its original evaluated bar. The section is the coaction and the higher
 maps apply the free functor to the iterated carrier coaction. -/
def emEvaluatedCoactionRightExtraDegeneracy (Q : T.adj.toComonad.Coalgebra) :
    RightExtraDegeneracy (emEvaluatedAugmented Q.A) where
  s' := Q.a
  s := iterateCoaction Q
  s'_comp_ε := by
    rw [evaluated_augmentation]
    exact Q.counit
  s₀_comp_δ₀ := by
    rw [evaluated_face, barFaceApp_of_val_zero rfl, rightActionPow_zero, evaluated_augmentation]
    apply Algebra.Hom.ext
    let t : Q.A.A ⟶ T.obj Q.A.A := coactCarrier Q
    change T.map t ≫ T.μ.app Q.A.A = (T.adj.counit.app Q.A).f ≫ t
    rw [adj_counit_carrier]
    exact Q.a.h
  s_comp_δ_last n := by
    rw [evaluated_face, barFaceApp_of_val_last rfl, algebraLeftModule_action_app]
    let F := monadPow T n ⋙ T.free
    let t : Q.A.A ⟶ T.obj Q.A.A := coactCarrier Q
    change F.map t ≫ F.map Q.A.a = 𝟙 (F.obj Q.A.A)
    have hc : t ≫ Q.A.a = 𝟙 Q.A.A := calc
      _ = T.forget.map (Q.a ≫ T.adj.toComonad.ε.app Q.A) :=
        congrArg (t ≫ ·) (adj_counit_carrier Q.A).symm
      _ = _ := congrArg T.forget.map Q.counit
    exact (F.map_comp _ _).symm.trans ((F.congr_map hc).trans (F.map_id _))
  s_comp_δ := iterateCoaction_face Q
  s_comp_σ n i := by
    rw [evaluated_degeneracy, evaluated_degeneracy, barEtaAtPos_rev, barEtaAtPos_rev,
      fin_rev_castSucc]
    rw [show etaAtPos T (n + 1) i.rev.succ Q.A.A =
      etaAtPos T n i.rev (T.obj Q.A.A) from etaAtPos_succ_eq n i.rev Q.A.A]
    let t : Q.A.A ⟶ T.obj Q.A.A := coactCarrier Q
    change T.free.map ((monadPow T n).map t) ≫
        T.free.map (etaAtPos T n i.rev (T.obj Q.A.A)) =
      T.free.map (etaAtPos T n i.rev Q.A.A) ≫ T.free.map ((monadPow T (n + 1)).map t)
    rw [← T.free.map_comp, ← T.free.map_comp]
    exact T.free.congr_map (etaAtPos_naturality T n i.rev t)

/-- The section of the evaluated augmentation is the given comonad coaction. -/
theorem emEvaluatedCoactionRightExtraDegeneracy_s' (Q : T.adj.toComonad.Coalgebra) :
    (emEvaluatedCoactionRightExtraDegeneracy Q).s' = Q.a := by
  unfold emEvaluatedCoactionRightExtraDegeneracy
  rfl

/-- Each higher extra degeneracy is the free map on the iterated carrier coaction. -/
theorem emEvaluatedCoactionRightExtraDegeneracy_s (Q : T.adj.toComonad.Coalgebra) (n : ℕ) :
    (emEvaluatedCoactionRightExtraDegeneracy Q).s n = T.free.map ((monadPow T n).map Q.a.f) := by
  unfold emEvaluatedCoactionRightExtraDegeneracy
  rfl

/-- Coassociativity identifies the double extra insertion with a terminal ordinary degeneracy
following the extra insertion. -/
theorem emEvaluatedCoactionRightExtraDegeneracy_repeat
    (Q : T.adj.toComonad.Coalgebra) (n : ℕ) :
    (emEvaluatedCoactionRightExtraDegeneracy Q).s n ≫
        (emEvaluatedCoactionRightExtraDegeneracy Q).s (n + 1) =
      (emEvaluatedCoactionRightExtraDegeneracy Q).s n ≫
        (emEvaluatedAugmented Q.A).left.σ (Fin.last (n + 1)) := by
  rw [evaluated_degeneracy, barEtaAtPos_rev]
  have hrev : (Fin.last (n + 1)).rev = 0 := Fin.ext (by simp)
  rw [hrev]
  let F := monadPow T n ⋙ T.free
  let t : Q.A.A ⟶ T.obj Q.A.A := coactCarrier Q
  change F.map t ≫ F.map (T.map t) = F.map t ≫ F.map (T.map (T.η.app Q.A.A))
  have hc : t ≫ T.map (T.η.app Q.A.A) = t ≫ T.map t := calc
    _ = T.forget.map (Q.a ≫ T.adj.toComonad.δ.app Q.A) :=
      congrArg (t ≫ ·) (adj_comult_carrier Q.A).symm
    _ = _ := congrArg T.forget.map Q.coassoc
  rw [← F.map_comp, ← F.map_comp]
  exact F.congr_map hc.symm

end CategoryTheory.Monad
