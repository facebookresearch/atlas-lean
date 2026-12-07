/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-! An evaluated free-algebra bar map detects invertibility in any one degree. The monad
need not reflect isomorphisms on arbitrary maps: the actions and the unit give a retraction
of the mapped arrow onto the original carrier arrow for algebra morphisms. -/

@[expose] public section

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C} {A B : T.Algebra}

private theorem isIso_carrier_of_isIso_map (φ : A ⟶ B) [IsIso (T.map φ.f)] : IsIso φ.f := by
  let g := T.η.app B.A ≫ inv (T.map φ.f) ≫ A.a
  refine ⟨⟨g, ?_, ?_⟩⟩
  · dsimp only [g]
    have hη : φ.f ≫ T.η.app B.A = T.η.app A.A ≫ T.map φ.f := T.η.naturality φ.f
    rw [← Category.assoc φ.f, hη]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, A.unit]
  · dsimp only [g]
    simp only [Category.assoc, ← φ.h, IsIso.inv_hom_id_assoc, B.unit]

private theorem isIso_monadPow_map_iff (φ : A ⟶ B) (n : ℕ) :
    IsIso ((monadPow T n).map φ.f) ↔ IsIso φ.f := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    constructor
    · intro h
      have hm : IsIso ((monadPow T n).map ((T.free.map φ.f).f)) := h
      let _ : IsIso (T.map φ.f) := (ih (T.free.map φ.f)).mp hm
      exact isIso_carrier_of_isIso_map φ
    · intro h
      let _ := h
      infer_instance

/-- The carrier map of the evaluated degree-`n` component is the free-algebra map of
`(monadPow T n).map φ.f`, hence applies `T` once more. -/
theorem emHom_eval_degree_f (φ : A ⟶ B) (n : ℕ) :
    (emEvalAlgebra.map ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n)))).f =
      T.map ((monadPow T n).map φ.f) := by
  change (((emHom φ).left.app (Opposite.op (SimplexCategory.mk n))).app
    (Discrete.mk PUnit.unit)).f = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change ((emRightModule (T := T)).functor.map ((monadPow T n).map φ.f) ≫ 𝟙 _).f = _
  rw [Category.comp_id]
  exact emRightModule_functor_map_f ((monadPow T n).map φ.f)

/-- With the usual power indexing, the evaluated degree-`n` carrier map is
`(monadPow T (n + 1)).map φ.f` after the native identifications of its endpoints. -/
theorem emHom_eval_degree_f_pow (φ : A ⟶ B) (n : ℕ) :
    (monadPow T (n + 1)).map φ.f ≫ eqToHom (monadPow_succ_obj_eq T n B.A) =
      eqToHom (monadPow_succ_obj_eq T n A.A) ≫
        (emEvalAlgebra.map ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n)))).f :=
  (monadPow_succ_obj_eq_naturality T n φ.f).trans
    (congrArg (fun f ↦ eqToHom (monadPow_succ_obj_eq T n A.A) ≫ f)
      (emHom_eval_degree_f φ n).symm)

/-- For an algebra morphism, its evaluated simplicial bar component in any one degree
is an isomorphism exactly when the algebra morphism itself is an isomorphism. -/
theorem isIso_emHom_eval_degree_iff (φ : A ⟶ B) (n : ℕ) :
    IsIso (emEvalAlgebra.map ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n)))) ↔
      IsIso φ := by
  let d := emEvalAlgebra.map ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n)))
  have hc : d.f = T.map ((monadPow T n).map φ.f) := emHom_eval_degree_f φ n
  constructor
  · intro hd
    let _ : IsIso d := hd
    have hmap : IsIso (T.map ((monadPow T n).map φ.f)) := by
      rw [← hc]
      exact T.forget.map_isIso d
    have he := monadPow_succ_obj_eq_naturality T n φ.f
    have hpow : IsIso ((monadPow T (n + 1)).map φ.f) := by
      let _ := hmap
      apply (isIso_comp_right_iff _ (eqToHom (monadPow_succ_obj_eq T n B.A))).mp
      rw [he]
      infer_instance
    let _ := (isIso_monadPow_map_iff φ (n + 1)).mp hpow
    exact algebra_iso_of_iso T φ
  · intro hφ
    let _ : IsIso φ := hφ
    let _ : IsIso φ.f := T.forget.map_isIso φ
    have hd : IsIso d.f := by
      rw [hc]
      exact Functor.map_isIso (T : C ⥤ C) ((monadPow T n).map φ.f)
    exact algebra_iso_of_iso T d

end CategoryTheory.Monad
