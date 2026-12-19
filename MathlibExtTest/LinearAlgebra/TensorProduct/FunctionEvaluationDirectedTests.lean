/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationDirected
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.Fintype.Basic

/-!
Two Boolean observations can be evaluated together with a nonzero square-zero coefficient.
A stage seeing only one observation cannot produce their sum.
-/

noncomputable section

open scoped TensorProduct

namespace FunctionEvaluationDirectedTest

private abbrev Point := Bool → Bool
private abbrev B := TrivSqZeroExt ℤ ℤ

private def visible (s : Finset Bool) : Subalgebra ℤ (Point → ℤ) where
  carrier := { f | ∀ x y : Point, (∀ j ∈ s, x j = y j) → f x = f y }
  add_mem' hf hg x y h := by simp only [Pi.add_apply, hf x y h, hg x y h]
  mul_mem' hf hg x y h := by simp only [Pi.mul_apply, hf x y h, hg x y h]
  zero_mem' _ _ _ := rfl
  one_mem' _ _ _ := rfl
  algebraMap_mem' _ _ _ _ := rfl

private theorem visible_mono : Monotone visible := by
  intro s t h f hf x y he
  exact hf x y (fun j hj ↦ he j (h hj))

private theorem visible_directed : Directed (· ≤ ·) visible :=
  fun s t ↦ ⟨s ∪ t, visible_mono Finset.subset_union_left,
    visible_mono Finset.subset_union_right⟩

private def observe (j : Bool) (x : Point) : ℤ := if x j then 1 else 0

private def observation {s : Finset Bool} (j : Bool) (hj : j ∈ s) : visible s :=
  ⟨observe j, fun x y h ↦ by unfold observe; rw [h j hj]⟩

private def η : B := TrivSqZeroExt.inr 1

example : η ∈ TrivSqZeroExt.kerIdeal ℤ ℤ :=
  (TrivSqZeroExt.mem_kerIdeal_iff_inr ℤ ℤ η).mpr rfl

private theorem η_ne_zero : η ≠ 0 := fun h ↦
  one_ne_zero (congrArg (TrivSqZeroExt.snd : B → ℤ) h)

private def atBoth : visible Finset.univ ⊗[ℤ] B :=
  observation false (Finset.mem_univ _) ⊗ₜ[ℤ] η + observation true (Finset.mem_univ _) ⊗ₜ[ℤ] η

private abbrev S := ⨆ s : Finset Bool, visible s
private def includeBoth : visible Finset.univ ⊗[ℤ] B →ₐ[ℤ] S ⊗[ℤ] B :=
  Algebra.TensorProduct.map (Subalgebra.inclusion (le_iSup visible Finset.univ)) (.id ℤ B)

private def fromSingleton (j : Bool) : S ⊗[ℤ] B :=
  Algebra.TensorProduct.map (Subalgebra.inclusion (le_iSup visible {j})) (.id ℤ B)
    (observation j (Finset.mem_singleton_self j) ⊗ₜ[ℤ] η)

private def ambient : S ⊗[ℤ] B := fromSingleton false + fromSingleton true

private theorem includeBoth_eq : includeBoth atBoth = ambient := by
  rw [includeBoth, atBoth, map_add]
  rfl

private def neither : Point := fun _ ↦ false
private def only (j : Bool) : Point := fun k ↦ decide (k = j)
private def both : Point := fun _ ↦ true

private theorem eval_atBoth (x : Point) :
    (visible Finset.univ).tensorEvalPi B atBoth x = observe false x • η + observe true x • η := by
  simp only [atBoth, map_add, Subalgebra.tensorEvalPi_apply,
    Subalgebra.tensorEval_tmul]
  rfl

example : (visible Finset.univ).tensorEvalPi B atBoth neither = 0 := by
  rw [eval_atBoth]
  change (0 : ℤ) • η + (0 : ℤ) • η = 0
  simp

example : (visible Finset.univ).tensorEvalPi B atBoth (only false) = η := by
  rw [eval_atBoth]
  change (1 : ℤ) • η + (0 : ℤ) • η = η
  simp

example : (visible Finset.univ).tensorEvalPi B atBoth (only true) = η := by
  rw [eval_atBoth]
  change (0 : ℤ) • η + (1 : ℤ) • η = η
  simp

example : (S.tensorEvalPi B (includeBoth atBoth)) both = η + η := by
  have eq := DFunLike.congr_fun (Subalgebra.tensorEvalPi_comp_inclusion (B := B)
    (le_iSup visible Finset.univ)) atBoth
  change S.tensorEvalPi B (includeBoth atBoth) = _ at eq
  rw [eq, eval_atBoth]
  change (1 : ℤ) • η + (1 : ℤ) • η = η + η
  simp

/-- Each singleton observation contributes one copy of `η` at the point with both bits set. -/
example : S.tensorEvalPi B ambient both = η + η := by
  simp only [ambient, fromSingleton, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_add, Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
  change (1 : ℤ) • η + (1 : ℤ) • η = η + η
  simp only [one_smul]

private theorem eval_eq_of_agree {s : Finset Bool} {x y : Point}
    (agree : ∀ j ∈ s, x j = y j) (z : visible s ⊗[ℤ] B) :
    (visible s).tensorEvalPi B z x = (visible s).tensorEvalPi B z y := by
  induction z using TensorProduct.inductionOn with
  | tmul f b =>
    simp only [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
    rw [f.property x y agree]
  | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw]

private theorem eval_not_in_range_of_missing {s : Finset Bool} {j : Bool} (hj : j ∉ s) :
    (visible Finset.univ).tensorEvalPi B atBoth ∉ ((visible s).tensorEvalPi B).range := by
  rintro ⟨t, ht⟩
  have agree : ∀ k ∈ s, (only j) k = neither k := by
    intro k hk
    have h : k ≠ j := fun he ↦ hj (he ▸ hk)
    simp [only, neither, h]
  have h := eval_eq_of_agree agree t
  change (visible s).tensorEvalPi B t = (visible Finset.univ).tensorEvalPi B atBoth at ht
  rw [ht, eval_atBoth, eval_atBoth] at h
  apply η_ne_zero
  cases j
  · change (1 : ℤ) • η + (0 : ℤ) • η = (0 : ℤ) • η + (0 : ℤ) • η at h
    simpa using h
  · change (0 : ℤ) • η + (1 : ℤ) • η = (0 : ℤ) • η + (0 : ℤ) • η at h
    simpa using h

example : (visible Finset.univ).tensorEvalPi B atBoth ∉
    ((visible {false}).tensorEvalPi B).range :=
  eval_not_in_range_of_missing (j := true) (by decide)

example : (visible Finset.univ).tensorEvalPi B atBoth ∉
    ((visible {true}).tensorEvalPi B).range :=
  eval_not_in_range_of_missing (j := false) (by decide)

example : ∃ (s : Finset Bool) (t : visible s ⊗[ℤ] B), false ∈ s ∧ true ∈ s ∧
    (visible s).tensorEvalPi B t = (visible Finset.univ).tensorEvalPi B atBoth := by
  have h : (visible Finset.univ).tensorEvalPi B atBoth ∈ (S.tensorEvalPi B).range :=
    ⟨includeBoth atBoth, DFunLike.congr_fun
      (Subalgebra.tensorEvalPi_comp_inclusion (le_iSup visible Finset.univ)) atBoth⟩
  rw [Subalgebra.tensorEvalPi_range_iSup_of_directed visible visible_directed] at h
  have hd : Directed (· ≤ ·) (fun s ↦ ((visible s).tensorEvalPi B).range) := by
    intro s t
    obtain ⟨u, hs, ht⟩ := visible_directed s t
    exact ⟨u, Subalgebra.tensorEvalPi_range_mono hs, Subalgebra.tensorEvalPi_range_mono ht⟩
  change _ ∈ (↑(⨆ s, ((visible s).tensorEvalPi B).range) : Set (Point → B)) at h
  rw [Subalgebra.coe_iSup_of_directed hd] at h
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
  obtain ⟨t, ht⟩ := (AlgHom.mem_range _).mp hs
  exact ⟨s, t, by_contra fun hn ↦ eval_not_in_range_of_missing hn hs,
    by_contra fun hn ↦ eval_not_in_range_of_missing hn hs, ht⟩

example : ∃ (s : Finset Bool) (t : visible s ⊗[ℤ] B), false ∈ s ∧ true ∈ s ∧
    Algebra.TensorProduct.map (Subalgebra.inclusion (le_iSup visible s)) (.id ℤ B) t = ambient := by
  obtain ⟨s, t, ht⟩ := Subalgebra.exists_tensor_of_directed_iSup visible visible_directed ambient
  have he : (visible s).tensorEvalPi B t = (visible Finset.univ).tensorEvalPi B atBoth := by
    have hleft := DFunLike.congr_fun
      (Subalgebra.tensorEvalPi_comp_inclusion (le_iSup visible s)) t
    have hright := DFunLike.congr_fun
      (Subalgebra.tensorEvalPi_comp_inclusion (le_iSup visible Finset.univ)) atBoth
    exact hleft.symm.trans
      ((congrArg (S.tensorEvalPi B) (ht.trans includeBoth_eq.symm)).trans hright)
  exact ⟨s, t, by_contra fun hn ↦ eval_not_in_range_of_missing hn ⟨t, he⟩,
    by_contra fun hn ↦ eval_not_in_range_of_missing hn ⟨t, he⟩, ht⟩

#print axioms Subalgebra.exists_tensor_of_directed_iSup
#print axioms Subalgebra.tensorEvalPi_range_iSup_of_directed

end FunctionEvaluationDirectedTest
