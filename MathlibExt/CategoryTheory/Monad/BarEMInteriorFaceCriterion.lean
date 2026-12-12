/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-! # Interior faces of the evaluated Eilenberg–Moore bar -/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem carrier_iso_of_map_iso {A B : T.Algebra} (f : A ⟶ B)
    [IsIso (T.map f.f)] : IsIso f.f := by
  refine ⟨⟨T.η.app B.A ≫ inv (T.map f.f) ≫ A.a, ?_, ?_⟩⟩
  · have hn : f.f ≫ T.η.app B.A = T.η.app A.A ≫ T.map f.f := T.η.naturality f.f
    rw [← Category.assoc f.f, hn, Category.assoc, IsIso.hom_inv_id_assoc, A.unit]
  · simp only [Category.assoc]
    rw [← f.h, IsIso.inv_hom_id_assoc, B.unit]

private theorem carrier_iso_of_pow_map_iso (n : ℕ) {A B : T.Algebra} (f : A ⟶ B)
    (h : IsIso ((monadPow T n).map f.f)) : IsIso f.f := by
  induction n generalizing A B with
  | zero => exact h
  | succ n ih =>
    let : IsIso (T.map f.f) := ih (T.free.map f.f) h
    exact carrier_iso_of_map_iso f

private theorem free_action_iso_iff (A : T.Algebra) : IsIso (T.μ.app A.A) ↔ IsIso A.a := by
  constructor
  · intro h
    let : IsIso (T.μ.app A.A) := h
    have he : T.η.app (T.obj A.A) = T.map (T.η.app A.A) :=
      (cancel_mono (T.μ.app A.A)).mp ((T.left_unit A.A).trans (T.right_unit A.A).symm)
    refine ⟨⟨T.η.app A.A, ?_, A.unit⟩⟩
    calc
      A.a ≫ T.η.app A.A = T.η.app (T.obj A.A) ≫ T.map A.a := T.η.naturality A.a
      _ = 𝟙 _ := by
        rw [he, ← T.map_comp, A.unit]
        exact T.toFunctor.map_id A.A
  · intro h
    let : IsIso A.a := h
    have he : T.η.app A.A = inv A.a :=
      (cancel_mono A.a).mp (A.unit.trans (IsIso.inv_hom_id _).symm)
    have hη : T.η.app (T.obj A.A) = T.map (T.η.app A.A) := by
      let : IsIso (T.η.app A.A) := he.symm ▸ inferInstanceAs (IsIso (inv A.a))
      exact (cancel_epi (T.η.app A.A)).mp (T.η.naturality (T.η.app A.A))
    have hi : IsIso (T.η.app (T.obj A.A)) := hη.symm ▸
      (T.toFunctor.mapIso (@asIso C _ _ _ (T.η.app A.A)
        (he.symm ▸ inferInstanceAs (IsIso (inv A.a))))).isIso_hom
    let : IsIso (T.η.app (T.obj A.A)) := hi
    exact (isIso_comp_left_iff _ _).mp (by rw [T.left_unit]; infer_instance)

private theorem mapped_muAtPos_iso_iff (n : ℕ) (i : Fin n) (A : T.Algebra) :
    IsIso (T.map (muAtPos T n i A.A)) ↔ IsIso A.a := by
  induction n generalizing A with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (motive := fun j ↦ IsIso (T.map (muAtPos T (n + 1) j A.A)) ↔ IsIso A.a)
      ?_ (fun j ↦ ?_) i
    · change IsIso (T.map ((monadPow T n).map (T.μ.app A.A))) ↔ IsIso A.a
      refine Iff.trans ?_ (free_action_iso_iff A)
      constructor
      · intro h
        let : IsIso (T.map ((monadPow T n).map (T.μ.app A.A))) := h
        let f := (emAction (T := T)).app A.A
        have hn := monadPow_succ_obj_eq_naturality T n f.f
        have hi : IsIso ((monadPow T (n + 1)).map f.f ≫
            eqToHom (monadPow_succ_obj_eq T n (T.obj A.A))) := by
          rw [hn]
          exact IsIso.comp_isIso'
            (eqToIso (monadPow_succ_obj_eq T n (T.obj (T.obj A.A)))).isIso_hom h
        exact carrier_iso_of_pow_map_iso (n + 1) f ((isIso_comp_right_iff _ _).mp hi)
      · intro h
        let : IsIso (T.μ.app A.A) := h
        exact (T.toFunctor.mapIso ((monadPow T n).mapIso (asIso (T.μ.app A.A)))).isIso_hom
    · rw [show muAtPos T (n + 1) j.succ A.A = muAtPos T n j (T.obj A.A) from
        muAtPos_succ_eq n j A.A]
      exact (ih j (T.free.obj A.A)).trans (free_action_iso_iff A)

/-- An interior face of the original evaluated bar is an isomorphism exactly when the
algebra action is. The interior label is `i + 1` for `i : Fin n`, so neither endpoint is used. -/
theorem emEvaluatedAugmented_interiorFace_isIso_iff (A : T.Algebra) {n : ℕ} (i : Fin n) :
    IsIso ((emEvaluatedAugmented A).left.δ (i.succ.castSucc : Fin (n + 2))) ↔ IsIso A.a := by
  refine (isIso_iff_of_reflects_iso _ T.forget).symm.trans ?_
  rw [emEvaluatedAugmented_left]
  change IsIso (T.forget.map (emEvalAlgebra.map
    ((emBar A).map (SimplexCategory.δ (i.succ.castSucc : Fin (n + 2))).op))) ↔ _
  rw [emBar_map_δ_op]
  change IsIso ((barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) n
    (i.succ.castSucc : Fin (n + 2)) ⟨PUnit.unit⟩).f) ↔ _
  rw [barFaceApp_of_middle (k := i) rfl, emRightModule_functor_map_f]
  exact mapped_muAtPos_iso_iff n i.rev A

end CategoryTheory.Monad
