/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-! # Degeneracies of the evaluated Eilenberg–Moore bar -/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem map_injective_into_free {X Y : C} {f g : X ⟶ T.obj Y}
    (h : T.map f = T.map g) : f = g := by
  have hf : f ≫ T.η.app (T.obj Y) = T.η.app X ≫ T.map f := T.η.naturality f
  have hg : g ≫ T.η.app (T.obj Y) = T.η.app X ≫ T.map g := T.η.naturality g
  let : IsSplitMono (T.η.app (T.obj Y)) := IsSplitMono.mk' ⟨T.μ.app Y, T.left_unit Y⟩
  apply (cancel_mono (T.η.app (T.obj Y))).mp
  rw [hf, hg, h]

private theorem pow_map_injective_into_free (n : ℕ) {X Y : C} {f g : X ⟶ T.obj Y}
    (h : (monadPow T n).map f = (monadPow T n).map g) : f = g := by
  induction n generalizing X Y with
  | zero => exact h
  | succ n ih => exact map_injective_into_free (T := T) (ih h)

private theorem mapped_unit_iso_iff (n : ℕ) (A : T.Algebra) :
    IsIso (T.map ((monadPow T n).map (T.η.app A.A))) ↔ IsIso A.a := by
  let F := monadPow T n ⋙ T.toFunctor
  change IsIso (F.map (T.η.app A.A)) ↔ IsIso A.a
  constructor
  · intro h
    let e := @asIso C _ _ _ (F.map (T.η.app A.A)) h
    have hs : e.hom ≫ F.map A.a = 𝟙 (F.obj A.A) := by
      change F.map (T.η.app A.A) ≫ F.map A.a = 𝟙 (F.obj A.A)
      rw [← F.map_comp, A.unit]
      exact F.map_id A.A
    have hr : F.map A.a = e.inv := e.hom_comp_eq_id.mp hs
    have hi : F.map (A.a ≫ T.η.app A.A) = F.map (𝟙 (T.obj A.A)) := by
      rw [F.map_comp, hr]
      exact e.inv_hom_id.trans (F.map_id (T.obj A.A)).symm
    have hh : (monadPow T n).map (A.a ≫ T.η.app A.A) = (monadPow T n).map (𝟙 _) := by
      -- The iterate of the target is a free carrier up to the native power transport.
      let e := eqToIso (monadPow_obj_T_comm T n A.A)
      apply (cancel_mono e.hom).mp
      apply map_injective_into_free (T := T)
      change T.map ((monadPow T n).map (A.a ≫ T.η.app A.A)) =
        T.map ((monadPow T n).map (𝟙 (T.obj A.A))) at hi
      rw [T.map_comp, T.map_comp, hi]
    exact ⟨⟨T.η.app A.A, pow_map_injective_into_free n hh, A.unit⟩⟩
  · intro h
    let : IsIso A.a := h
    have he : T.η.app A.A = inv A.a :=
      (cancel_mono A.a).mp (A.unit.trans (IsIso.inv_hom_id _).symm)
    rw [he]
    exact (F.mapIso (asIso (inv A.a))).isIso_hom

private theorem free_action_iso_iff (A : T.Algebra) : IsIso (T.μ.app A.A) ↔ IsIso A.a := by
  have h : T.map (T.η.app A.A) ≫ T.μ.app A.A = 𝟙 (T.obj A.A) := T.right_unit A.A
  let : IsIso (𝟙 (T.obj A.A)) := (Iso.refl (T.obj A.A)).isIso_hom
  have he : IsIso (T.μ.app A.A) ↔ IsIso (T.map (T.η.app A.A)) := by
    constructor
    · intro hi
      let : IsIso (T.μ.app A.A) := hi
      exact IsIso.of_isIso_fac_right h
    · intro hi
      let : IsIso (T.map (T.η.app A.A)) := hi
      exact IsIso.of_isIso_fac_left h
  exact he.trans (mapped_unit_iso_iff 0 A)

private theorem mapped_etaAtPos_iso_iff (n : ℕ) (i : Fin (n + 1)) (A : T.Algebra) :
    IsIso (T.map (etaAtPos T n i A.A)) ↔ IsIso A.a := by
  induction n generalizing A with
  | zero => exact mapped_unit_iso_iff 0 A
  | succ n ih =>
    refine Fin.cases (motive := fun j ↦ IsIso (T.map (etaAtPos T (n + 1) j A.A)) ↔ IsIso A.a)
      ?_ (fun j ↦ ?_) i
    · exact mapped_unit_iso_iff (n + 1) A
    · rw [show etaAtPos T (n + 1) j.succ A.A = etaAtPos T n j (T.obj A.A) from
        etaAtPos_succ_eq n j A.A]
      exact (ih j (T.free.obj A.A)).trans (free_action_iso_iff A)

/-- An original degeneracy of the evaluated Eilenberg–Moore bar is an isomorphism exactly
when the algebra action is. The inserted unit occurs at the reversed position `i.rev`. -/
theorem emEvaluatedAugmented_degeneracy_isIso_iff (A : T.Algebra) {n : ℕ} (i : Fin (n + 1)) :
    IsIso ((emEvaluatedAugmented A).left.σ i) ↔ IsIso A.a := by
  refine (isIso_iff_of_reflects_iso _ T.forget).symm.trans ?_
  rw [emEvaluatedAugmented_left]
  change IsIso ((emEvalAlgebra.map ((emBar A).map (SimplexCategory.σ i).op)).f) ↔ _
  rw [emBar_map_σ_op]
  change IsIso (((barDegeneracy (T := T) (R := emRightModule) (L := algebraLeftModule A)
      n i).app ⟨PUnit.unit⟩).f) ↔ _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  exact mapped_etaAtPos_iso_iff n i.rev A

end CategoryTheory.Monad
