/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FourComplementarySubspaces
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Module LinearMap FourSubspaces

namespace FourSubspaceTest

private abbrev ComplFamily {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (P : Fin 4 → Submodule K E) := Pairwise (fun i j => IsCompl (P i) (P j))

private lemma model_refl {K X : Type*} [Field K] [AddCommGroup X] [Module K X] (T : End K X) :
    LabelIso (model T) (model T) := ⟨LinearEquiv.refl K _, fun _ => Submodule.map_id _⟩

private abbrev scalar (t : ℚ) : End ℚ ℚ := t • 1

private lemma scalar_unit (t : ℚ) (h : t ≠ 0) : IsUnit (scalar t) := by
  apply (Module.End.isUnit_iff _).mpr
  change Function.Bijective (fun x : ℚ => t * x)
  exact ⟨fun _ _ hxy => mul_left_cancel₀ h hxy, fun x => ⟨t⁻¹ * x, mul_inv_cancel_left₀ h x⟩⟩

private lemma scalar_transverse (r : ℚ) (hr : r ≠ 0) (h₁ : r ≠ 1) :
    ComplFamily (model (scalar r)) := by
  apply (comp_model_iff _).mpr
  refine ⟨scalar_unit r hr, ?_⟩
  have h : scalar r - 1 = scalar (r - 1) := by simp [scalar, sub_smul]
  rw [h]; exact scalar_unit _ (sub_ne_zero.mpr h₁)

-- Four lines with scalar slopes two and one half are both transverse. Swapping the axes would
-- exchange the slopes, but preserving the four labels does not allow this change.
example : ComplFamily (model (scalar 2)) ∧ ComplFamily (model (scalar (1/2))) ∧
    ¬ LabelIso (model (scalar 2)) (model (scalar (1/2))) := by
  refine ⟨scalar_transverse _ (by norm_num) (by norm_num),
    scalar_transverse _ (by norm_num) (by norm_num), fun h => ?_⟩
  obtain ⟨f, hf⟩ := (labelIso_iff_similar_of_models (model_refl _) (model_refl _)).mp h
  have he := hf 1
  change f ((2 : ℚ) • (1 : ℚ)) = (1 / 2 : ℚ) • f 1 at he
  rw [map_smul, smul_eq_mul, smul_eq_mul] at he
  have hz : f 1 = 0 := by linarith
  exact one_ne_zero (f.injective (hz.trans f.map_zero.symm))

-- Swapping a basis inside X changes the operator, but preserves all four labels in X × X.
example : let T := (scalar 2).prodMap (scalar 3); let S := (scalar 3).prodMap (scalar 2)
    T ≠ S ∧ LabelIso (model T) (model S) := by
  dsimp only
  constructor
  · intro h
    have h₀ := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
    norm_num [scalar] at h₀
  · apply (labelIso_iff_similar_of_models (model_refl _) (model_refl _)).mpr
    exact ⟨LinearEquiv.prodComm ℚ ℚ ℚ, fun _ => rfl⟩

-- The value 1 repeats the diagonal, so invertibility of T alone is not sufficient.
example : IsUnit (1 : End ℚ ℚ) ∧ ¬ ComplFamily (model (1 : End ℚ ℚ)) := by
  refine ⟨isUnit_one, fun h => ?_⟩
  simpa using ((comp_model_iff _).mp h).2

private abbrev K := ZMod 2
private abbrev Plane := K × K
private def fib : End K Plane := (snd K K K).prod (fst K K K + snd K K K)

-- Over the two-element field this nonscalar operator has neither 0 nor 1 as an eigenvalue.
private lemma fib_units : IsUnit fib ∧ IsUnit (fib - 1) := by
  apply And.intro
  · apply (Module.End.isUnit_iff _).mpr
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      have h₁ : b = d := congrArg Prod.fst h
      have h₂ : a + b = c + d := congrArg Prod.snd h
      subst d; exact Prod.ext (add_right_cancel h₂) rfl
    · rintro ⟨a, b⟩; exact ⟨(b-a, a), Prod.ext rfl (sub_add_cancel _ _)⟩
  · apply (Module.End.isUnit_iff _).mpr
    have act (v : Plane) : (fib - 1) v = (v.2-v.1, v.1) := by
      exact Prod.ext rfl (show v.1 + v.2 - v.2 = v.1 from add_sub_cancel_right _ _)
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      rw [act, act] at h
      have h₁ : a = c := congrArg Prod.snd h
      have h₂ : b-a = d-c := congrArg Prod.fst h
      subst c; exact Prod.ext rfl (sub_left_inj.mp h₂)
    · rintro ⟨a,b⟩; exact ⟨(b,a+b), (act _).trans (Prod.ext (add_sub_cancel_right _ _) rfl)⟩

example : ComplFamily (model fib) ∧
    ∃ T : End K (model fib 0), IsUnit T ∧ IsUnit (T - 1) ∧ LabelIso (model fib) (model T) := by
  have h := (comp_model_iff fib).mpr fib_units
  exact ⟨h, exists_graph_model _ h⟩

end FourSubspaceTest
