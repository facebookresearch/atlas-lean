/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-! # The last face of the evaluated Eilenberg–Moore bar detects invertible actions -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem mono_of_mono_monadMap {X Y : C} (f : X ⟶ Y)
    [Mono (T.η.app X)] [Mono (T.map f)] : Mono f := by
  have hn : f ≫ T.η.app Y = T.η.app X ≫ T.map f := T.η.naturality f
  exact mono_of_mono_fac hn

private theorem mono_unit_free (X : C) : Mono (T.η.app (T.obj X)) := by
  let : IsSplitMono (T.η.app (T.obj X)) := IsSplitMono.mk' ⟨T.μ.app X, T.left_unit X⟩
  infer_instance

private theorem mono_unit_iterated_free (n : ℕ) (X : C) :
    Mono (T.η.app ((monadPow T n).obj (T.obj X))) := by
  induction n generalizing X with
  | zero => exact mono_unit_free X
  | succ n ih => exact ih (T.obj X)

private theorem mono_of_mono_monadPowMap (n : ℕ) {X Y : C} (f : X ⟶ Y)
    [Mono (T.η.app X)] (hf : Mono ((monadPow T n).map f)) : Mono f := by
  induction n generalizing X Y with
  | zero => exact hf
  | succ n ih =>
    let : Mono (T.η.app (T.obj X)) := mono_unit_free X
    let : Mono (T.map f) := ih (T.map f) hf
    exact mono_of_mono_monadMap (T := T) f

private theorem emLastFace_carrier_isIso_iff (A : T.Algebra) (n : ℕ) :
    IsIso (T.forget.map ((emEvaluatedAugmented A).left.δ (Fin.last (n + 1)))) ↔
      IsIso A.a := by
  rw [emEvaluatedAugmented_left]
  change IsIso (T.forget.map (emEvalAlgebra.map
    ((emBar A).map (SimplexCategory.δ (Fin.last (n + 1))).op))) ↔ _
  rw [emBar_map_δ_op]
  change IsIso ((barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) n
    (Fin.last (n + 1)) ⟨PUnit.unit⟩).f) ↔ _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  constructor
  · intro h
    let : IsIso (T.map ((monadPow T n).map A.a)) := h
    let : Mono (T.η.app ((monadPow T n).obj (T.obj A.A))) := mono_unit_iterated_free n A.A
    let : Mono ((monadPow T n).map A.a) :=
      mono_of_mono_monadMap (T := T) ((monadPow T n).map A.a)
    let : Mono (T.η.app (T.obj A.A)) := mono_unit_free A.A
    let : Mono A.a := mono_of_mono_monadPowMap (T := T) n A.a inferInstance
    let : IsSplitEpi A.a := IsSplitEpi.mk' ⟨T.η.app A.A, A.unit⟩
    exact isIso_of_mono_of_isSplitEpi A.a
  · intro h
    let : IsIso A.a := h
    exact (T.toFunctor.mapIso ((monadPow T n).mapIso (asIso A.a))).isIso_hom

/-- In every successor degree, the last face of the original evaluated bar is an isomorphism
if and only if the Eilenberg–Moore algebra action is. -/
theorem emEvaluatedAugmented_lastFace_isIso_iff (A : T.Algebra) (n : ℕ) :
    IsIso ((emEvaluatedAugmented A).left.δ (Fin.last (n + 1))) ↔ IsIso A.a :=
  (isIso_iff_of_reflects_iso _ T.forget).symm.trans (emLastFace_carrier_isIso_iff A n)

end CategoryTheory.Monad
